/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import MathlibExt.Geometry.LinearProgramming
import MathlibExt.Data.Finset.PrefixSet
import MathlibExt.Geometry.LinearProgrammingHalfspace
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Seidel's backward analysis with a fixed seed

Fix the first `d` of `d + n` indexed constraint rows for a linear objective in `ℝ^d`. Assume that
any feasible subsystem containing those rows has a unique maximizer at which exactly `d` rows
of that subsystem are tight. In a uniform ordering of the `n` remaining rows, the probability
at insertion `1 ≤ i ≤ n` that the prefix remains feasible and its optimal point changes is at
most `d / i`. A change forces the new row to be tight. Swapping two positions in the random
prefix preserves its unordered constraint set, so the probability that the last row is tight
is the average of the corresponding probabilities over the `i` positions. Infeasible prefixes
contribute zero to this average.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
  Spring 2020, Lecture 7, “Backwards Analysis for Randomized LP,” pp. 51–52, Figure 45.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
  The notes shuffle the entire prefix for their calculation; here the seed is not shuffled.
* The permutation reindexing uses the same double-counting argument as the analysis of prefix
  minima in `CSLibExt.Algorithms.Lean.Geometry.PrefixMinimumExpectation`.
-/

open Finset Set
open scoped BigOperators ENNReal
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry (LinearProgram)

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

private theorem tight_of_optimum_change {d n : ℕ} (lp : LinearProgram d n)
    (s : Finset (Fin n)) (j : Fin n) (x y : Fin d → ℝ) :
    let P (J : Finset (Fin n)) : Set (Fin d → ℝ) := ⋂ k ∈ (J : Set (Fin n)),
      {z | lp.A k ⬝ᵥ z ≤ lp.b k}
    x ∈ P s → IsMaxOn (dotProduct lp.c) (P s) x →
    (∀ z ∈ P s, IsMaxOn (dotProduct lp.c) (P s) z → z = x) →
    y ∈ P (insert j s) → IsMaxOn (dotProduct lp.c) (P (insert j s)) y →
    (∀ z ∈ P (insert j s), IsMaxOn (dotProduct lp.c) (P (insert j s)) z → z = y) →
    x ≠ y → lp.A j ⬝ᵥ y = lp.b j := by
  intro P hx hxmax hxuniq hy hymax hyuniq hne
  have hregion : P (insert j s) = P s ∩ {z | lp.A j ⬝ᵥ z ≤ lp.b j} := by
    ext z
    simp only [P, mem_iInter₂, Finset.coe_insert, mem_insert_iff, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun k hk => h k (.inr hk), h j (.inl rfl)⟩,
      fun ⟨hs, hj⟩ k hk => hk.elim (fun e => e ▸ hj) (hs k)⟩
  have hviol : lp.b j < lp.A j ⬝ᵥ x := by
    contrapose! hne
    have hx' : x ∈ P (insert j s) := hregion.symm ▸ ⟨hx, hne⟩
    exact hyuniq x hx' (hxmax.of_subset (hregion.symm ▸ inter_subset_left))
  have hconv : Convex ℝ (P s) := convex_iInter₂ fun k _ =>
    (convex_Iic (𝕜 := ℝ) (lp.b k)).linear_preimage (dotProductBilin ℝ ℝ (lp.A k))
  exact MathlibExt.Geometry.LinearProgramming.dot_product_eq_of_isMaxOn_inter_halfspace
    hconv lp.c (lp.A j) hx hxmax hxuniq hviol (hregion ▸ hy) (hregion ▸ hymax)

/-- **The optimum changes with probability at most `d / i`.** Let `lp` supply the coefficients
of a linear objective and `d + n` indexed inequalities in `ℝ^d`, with no sign restriction on
the coordinates. The theorem allows arbitrary constraint rows, including the roadmap page's
closed halfspaces with nonzero normals. For every subset of rows containing the first `d`,
assume that if its feasible region is nonempty, it has a unique maximizer at which exactly
`d` of the subset's rows are tight, counted by index. A row is tight when its inequality is an
equality. No separate boundedness assumption is needed: a maximizer bounds the objective
from above, and an empty feasible region has no objective values to bound.

Keep the first `d` rows fixed, and uniformly rearrange the `n` remaining row labels. For
`1 ≤ i ≤ n`, the probability, read as a real number, that the `i`-th random insertion leaves a
feasible system and changes its optimal point is at most `d / i`. Infeasible prefixes have no
optimal point and do not count as changes. The probability is the total PMF mass of the event.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 7,
“Backwards Analysis for Randomized LP,” pp. 51–52 (adapted to a fixed seed). -/
public theorem prob_optimum_changes_le {d n i : ℕ} (lp : LinearProgram d (d + n))
    (hi : 1 ≤ i) (hin : i ≤ n) :
    let seed := (univ : Finset (Fin (d + n))).filter (fun j => j.val < d)
    let P (s : Finset (Fin (d + n))) : Set (Fin d → ℝ) := ⋂ j ∈ (s : Set (Fin (d + n))),
      {x | lp.A j ⬝ᵥ x ≤ lp.b j}
    let Opt (s : Finset (Fin (d + n))) (x : Fin d → ℝ) :=
      x ∈ P s ∧ IsMaxOn (dotProduct lp.c) (P s) x
    let rows (order : List (Fin n)) (k : ℕ) :=
      seed ∪ (order.take k).toFinset.map (Fin.natAddEmb d)
    (∀ s, seed ⊆ s → ((P s).Nonempty → ∃! x, Opt s x) ∧
      ∀ x, Opt s x → (s.filter (fun j => lp.A j ⬝ᵥ x = lp.b j)).card = d) →
    ((uniformPermutation (List.finRange n)).toOuterMeasure
      {order | ∃ x y, Opt (rows order (i - 1)) x ∧ Opt (rows order i) y ∧ x ≠ y}).toReal ≤
        (d : ℝ) / i := by
  classical
  intro seed P Opt rows hprogram
  let xs := List.finRange n
  let Pos := Fin xs.length
  let Perm := Equiv.Perm Pos
  let row (σ : Perm) (k : Pos) := Fin.natAdd d (xs.get (σ k))
  let order (σ : Perm) := List.ofFn (fun k => xs.get (σ k))
  let last : Pos := ⟨i - 1, by have : xs.length = n := List.length_finRange; omega⟩
  let R (σ : Perm) (k : ℕ) := seed ∪ prefixSet (row σ) k
  let active (σ : Perm) (k : Pos) :=
    ∃ x, Opt (R σ i) x ∧ lp.A (row σ k) ⬝ᵥ x = lp.b (row σ k)
  let changed (σ : Perm) := ∃ x y, Opt (R σ (i - 1)) x ∧ Opt (R σ i) y ∧ x ≠ y
  have hlast : last.val + 1 = i := by dsimp [last]; omega
  have hrows (σ : Perm) (k : ℕ) (hk : k ≤ xs.length) : rows (order σ) k = R σ k := by
    have hp : ((order σ).take k).toFinset.map (Fin.natAddEmb d) = prefixSet (row σ) k := by
      induction k with
      | zero => simp [prefixSet_zero]
      | succ k ih =>
        have h : k < (order σ).length := by simpa [order] using hk
        rw [List.take_succ_eq_append_getElem h, List.toFinset_append, Finset.map_union,
          ih (by omega), prefixSet_succ_lt (row σ) k (by omega)]
        simp [order, row]
    exact congrArg (seed ∪ ·) hp
  have hrowInj (σ : Perm) : Function.Injective (row σ) :=
    (Fin.natAddEmb d).injective.comp ((List.nodup_finRange n).injective_get.comp σ.injective)
  have hchange (σ : Perm) (h : changed σ) : active σ last := by
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    have hs : R σ i = insert (row σ last) (R σ (i - 1)) := by
      rw [← hlast, show last.val + 1 - 1 = last.val by omega]
      simp only [R, prefixSet_succ_lt (row σ) last.val last.isLt, Finset.union_insert]
      rfl
    have huniq (s : Finset (Fin (d + n))) (hseed : seed ⊆ s) {z : Fin d → ℝ} (hz : Opt s z) :
        ∀ w, Opt s w → w = z := by
      obtain ⟨m, _, hm⟩ := (hprogram s hseed).1 ⟨z, hz.1⟩
      exact fun w hw => (hm w hw).trans (hm z hz).symm
    have hxuniq := huniq (R σ (i - 1)) subset_union_left hx
    have hyuniq := huniq (R σ i) subset_union_left hy
    refine ⟨y, hy, tight_of_optimum_change lp _ _ x y hx.1 hx.2 (fun w hw hm =>
      hxuniq w ⟨hw, hm⟩) ?_ ?_ ?_ hxy⟩
    · exact hs ▸ hy.1
    · exact hs ▸ hy.2
    · rw [← hs]
      exact fun w hw hm => hyuniq w ⟨hw, hm⟩
  -- Each order has at most `d` tight random positions, or none if infeasible.
  let positions := Finset.Iic last
  have hcount (σ : Perm) : (positions.filter (active σ)).card ≤ d := by
    by_cases hf : (P (R σ i)).Nonempty
    · obtain ⟨x, hx, huniq⟩ := (hprogram _ subset_union_left).1 hf
      rw [← (hprogram _ subset_union_left).2 x hx]
      apply card_le_card_of_injOn (row σ) _ (hrowInj σ).injOn
      intro k hk
      obtain ⟨hk, y, hy, hytight⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨mem_union_right _ ?_, huniq y hy ▸ hytight⟩
      exact (mem_prefixSet_iff _ _ _).mpr ⟨k, by
        have : k.val ≤ last.val := Fin.le_def.mp (Finset.mem_Iic.mp hk)
        omega, rfl⟩
    · rw [filter_eq_empty_iff.mpr (fun k _ ⟨x, hx, _⟩ => hf ⟨x, hx.1⟩), Finset.card_empty]
      exact Nat.zero_le _
  -- Swapping a prefix position with the last one preserves the set of rows in that prefix.
  let total (k : Pos) := ∑ σ : Perm, if active σ k then (1 : ℕ) else 0
  have htotal (k : Pos) (hk : k ∈ positions) : total k = total last := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k last))
    intro σ
    let τ := Equiv.swap k last
    have hrow (a : Pos) : row (σ * τ) a = row σ (τ a) := rfl
    have hτ (a : Pos) (ha : a.val < i) : (τ a).val < i := by
      have hkl : k.val ≤ last.val := Fin.le_def.mp (Finset.mem_Iic.mp hk)
      rw [show τ = Equiv.swap k last from rfl, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hR : R (σ * τ) i = R σ i := by
      apply congrArg (seed ∪ ·)
      ext r
      simp only [mem_prefixSet_iff, hrow]
      constructor
      · rintro ⟨a, ha, e⟩
        exact ⟨τ a, hτ a ha, e⟩
      · rintro ⟨a, ha, e⟩
        exact ⟨τ a, hτ a ha, by simpa only [τ, Equiv.swap_apply_self] using e⟩
    have hlastRow : row (σ * τ) last = row σ k := by rw [hrow, Equiv.swap_apply_right]
    have he : active (σ * τ) last ↔ active σ k := by simp only [active, hR, hlastRow]
    change (if active σ k then (1 : ℕ) else 0) = (if active (σ * τ) last then 1 else 0)
    simp only [he]
  have hsum : i * total last ≤ Fintype.card Perm * d := calc
    i * total last = ∑ k ∈ positions, total k := by
      rw [sum_congr rfl htotal, sum_const, Nat.nsmul_eq_mul, show positions.card = i from
        (Fin.card_Iic last).trans hlast]
    _ = ∑ σ : Perm, (positions.filter (active σ)).card := by
      dsimp only [total]
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => sum_boole (active σ) positions
    _ ≤ Fintype.card Perm * d := by
      simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset Perm)) fun σ _ => hcount σ)
  have hchanged : (univ.filter changed).card ≤ total last := by
    dsimp only [total]
    rw [sum_boole]
    exact card_le_card fun σ hσ => mem_filter.mpr ⟨mem_univ _, hchange σ (mem_filter.mp hσ).2⟩
  have hd : Cslib.Probability.PMF.uniformOfFintype Perm = PMF.uniformFintype Perm := by
    ext σ
    simp
  let E : Set Perm := {σ | changed σ}
  have hE : order ⁻¹' {l | ∃ x y, Opt (rows l (i - 1)) x ∧ Opt (rows l i) y ∧ x ≠ y} = E := by
    ext σ
    have hn : n = xs.length := List.length_finRange.symm
    simp only [Set.mem_preimage, mem_ofPred_eq, E, changed, hrows σ i (hin.trans_eq hn),
      hrows σ (i - 1) (by omega)]
  change ((uniformPermutation xs).toOuterMeasure _).toReal ≤ _
  rw [uniformPermutation, PMF.toOuterMeasure_map_apply, show
    (fun σ => List.ofFn (fun k => xs.get (σ k))) = order from rfl, hE, hd]
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = (univ.filter changed).card := Fintype.card_subtype changed
  rw [PMF.toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hcard]
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  have hnR : (0 : ℝ) < Fintype.card Perm := by exact_mod_cast Fintype.card_pos (α := Perm)
  apply (div_le_div_iff₀ hnR hiR).2
  rw [mul_comm _ (i : ℝ), mul_comm (d : ℝ)]
  exact_mod_cast (Nat.mul_le_mul_left i hchanged).trans hsum

end Cslib.Algorithms.Lean.Geometry
