/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Averaging a deletion bound over random vertex samples

`CrossingSampling.cubic_bound` is the probabilistic step of the crossing lemma, stated for abstract
finite sets. Suppose that on every vertex subset `t` the number of edges inside `t` is at most
`3 * |t|` plus the number of crossings with all four corners in `t`, and that there are at least
`4 * |s|` edges. Averaging this over random vertex subsets, in which each vertex is kept
independently, gives `|edges| ^ 3 / (64 * |s| ^ 2) ≤ |crossings|`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

noncomputable section

open Finset
open scoped BigOperators

namespace CrossingSampling

variable {V A E X : Type*} [DecidableEq V]

private def weight (p : ℝ) (s t : Finset V) : ℝ :=
  p ^ t.card * (1 - p) ^ (s \ t).card

private theorem sum_weight_containing (p : ℝ) {s r : Finset V} (hr : r ⊆ s) :
    (∑ t ∈ s.powerset, if r ⊆ t then weight p s t else 0) = p ^ r.card := by
  classical
  let g (v : V) := if v ∈ r then (0 : ℝ) else 1 - p
  have hprod : (∏ v ∈ s, (p + g v)) = p ^ r.card := by
    calc
      _ = (∏ v ∈ r, (p + g v)) * ∏ v ∈ s \ r, (p + g v) := by
        have hdisj : Disjoint (s \ r) r := by
          exact Finset.disjoint_left.mpr fun _ hv hr' => (Finset.mem_sdiff.mp hv).2 hr'
        rw [mul_comm, ← Finset.prod_union hdisj, sdiff_union_of_subset hr]
      _ = _ := by
        have h₁ : (∏ v ∈ r, (p + g v)) = p ^ r.card :=
          Finset.prod_eq_pow_card fun v hv => by simp [g, hv]
        have h₂ : (∏ v ∈ s \ r, (p + g v)) = 1 :=
          Finset.prod_eq_one fun v hv => by simp [g, (Finset.mem_sdiff.mp hv).2]
        rw [h₁, h₂, mul_one]
  rw [← hprod, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_const]
  by_cases h : r ⊆ t
  · rw [ite_eq_left h]
    unfold weight
    congr 1
    symm
    exact Finset.prod_eq_pow_card fun v hv => by
      have hv' := (Finset.mem_sdiff.mp hv).2
      exact ite_eq_right (show v ∉ r from fun hvr => hv' (h hvr))
  · rw [ite_eq_right h]
    simp only [Finset.subset_iff, not_forall] at h
    obtain ⟨v, hvr, hvt⟩ := h
    have hv : v ∈ s \ t := Finset.mem_sdiff.mpr ⟨hr hvr, hvt⟩
    rw [Finset.prod_eq_zero hv (by simp [g, hvr]), mul_zero]

private theorem sum_weight_count (p : ℝ) (s : Finset V) (a : Finset A)
    (support : A → Finset V) (k : ℕ)
    (hs : ∀ i ∈ a, support i ⊆ s) (hk : ∀ i ∈ a, (support i).card = k) :
    (∑ t ∈ s.powerset, weight p s t * ((a.filter fun i => support i ⊆ t).card : ℝ)) =
      (a.card : ℝ) * p ^ k := by
  classical
  calc
    _ = ∑ t ∈ s.powerset, ∑ i ∈ a, if support i ⊆ t then weight p s t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ a, ∑ t ∈ s.powerset, if support i ⊆ t then weight p s t else 0 :=
      Finset.sum_comm
    _ = _ := by
      trans ∑ _i ∈ a, p ^ k
      · exact Finset.sum_congr rfl fun i hi => by rw [sum_weight_containing p (hs i hi), hk i hi]
      · rw [Finset.sum_const, nsmul_eq_mul]

/-- The cubic crossing estimate: if `edges` has at least `4 * s.card` elements (`hdense`), every
edge has two distinct ends in `s`, every crossing has four distinct corners in `s`, and every
vertex subset `t ⊆ s` satisfies the planar deletion bound (the edges with both ends in `t` number
at most `3 * t.card` plus the crossings with all four corners in `t`), then
`edges.card ^ 3 / (64 * s.card ^ 2) ≤ crossings.card`. The density hypothesis is essential: a
graph with two vertices, one edge and no crossings satisfies all the other hypotheses but not the
conclusion. The proof averages the deletion bound over random subsets of `s` in which each vertex
is kept independently with probability `4 * s.card / edges.card`. -/
theorem cubic_bound (s : Finset V) (edges : Finset E) (crossings : Finset X)
    (ends : E → Finset V) (corners : X → Finset V)
    (he : ∀ e ∈ edges, ends e ⊆ s ∧ (ends e).card = 2)
    (hx : ∀ x ∈ crossings, corners x ⊆ s ∧ (corners x).card = 4)
    (hdense : 4 * s.card ≤ edges.card)
    (hdelete : ∀ t ⊆ s,
      (edges.filter fun e => ends e ⊆ t).card ≤
        3 * t.card + (crossings.filter fun x => corners x ⊆ t).card) :
    (edges.card : ℝ) ^ 3 / (64 * (s.card : ℝ) ^ 2) ≤ (crossings.card : ℝ) := by
  classical
  by_cases hs : s.card = 0
  · simp [hs]
  have hn : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hm : (0 : ℝ) < edges.card := by
    exact_mod_cast (show 0 < edges.card by omega)
  let p : ℝ := 4 * (s.card : ℝ) / edges.card
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    apply (div_le_one hm).mpr
    exact_mod_cast hdense
  have hv : ∀ v ∈ s, ({v} : Finset V) ⊆ s := fun _ hv => Finset.singleton_subset_iff.mpr hv
  have hsumVertex :
      (∑ t ∈ s.powerset, weight p s t * (t.card : ℝ)) = (s.card : ℝ) * p := by
    have hfilter (t : Finset V) (ht : t ∈ s.powerset) :
        (s.filter fun v => ({v} : Finset V) ⊆ t) = t := by
      ext v
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨And.right, fun h => ⟨Finset.mem_powerset.mp ht h, h⟩⟩
    have h := sum_weight_count p s s (fun v => {v}) 1 hv (fun _ _ => Finset.card_singleton _)
    rw [pow_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => by rw [hfilter t ht]
  have hsum := Finset.sum_le_sum (s := s.powerset) (fun t ht =>
    mul_le_mul_of_nonneg_left
      (show ((edges.filter fun e => ends e ⊆ t).card : ℝ) ≤
          3 * (t.card : ℝ) + (crossings.filter fun x => corners x ⊆ t).card by
        exact_mod_cast hdelete t (Finset.mem_powerset.mp ht))
      (show 0 ≤ weight p s t from mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp₁) _)))
  simp only [mul_add, Finset.sum_add_distrib, show ∀ a b : ℝ, a * (3 * b) = 3 * (a * b) by
    intro a b; ring, ← Finset.mul_sum] at hsum
  rw [sum_weight_count p s edges ends 2 (fun e he' => (he e he').1) (fun e he' => (he e he').2),
    sum_weight_count p s crossings corners 4 (fun x hx' => (hx x hx').1)
      (fun x hx' => (hx x hx').2),
    hsumVertex] at hsum
  have hpPos : 0 < p := by dsimp [p]; positivity
  have hpm : p * (edges.card : ℝ) = 4 * (s.card : ℝ) := by
    exact div_mul_cancel₀ _ hm.ne'
  have hedge : (edges.card : ℝ) * p ^ 2 = 4 * ((s.card : ℝ) * p) := by
    calc
      _ = (p * (edges.card : ℝ)) * p := by ring
      _ = _ := by rw [hpm]; ring
  rw [hedge] at hsum
  have h₁ : (s.card : ℝ) * p ≤ (crossings.card : ℝ) * p ^ 4 := by linarith
  have h₂ : (s.card : ℝ) ≤ (crossings.card : ℝ) * p ^ 3 := by
    apply (mul_le_mul_iff_right₀ hpPos).mp
    calc
      p * (s.card : ℝ) = (s.card : ℝ) * p := mul_comm _ _
      _ ≤ (crossings.card : ℝ) * p ^ 4 := h₁
      _ = p * ((crossings.card : ℝ) * p ^ 3) := by ring
  have h₃ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hm.le 3)
  rw [mul_assoc, ← mul_pow, hpm] at h₃
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  convert h₃ using 1 <;> ring

end CrossingSampling


end

end

end MathlibExt.Geometry.SzemerediTrotter
