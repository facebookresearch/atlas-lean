/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # Excluding fixed points in a signed cycle sum

Start with separated distinguished labels, then forbid a fixed point at one additional label
at a time. Removing that label preserves the order of the others and costs exactly one cycle.
This yields [Rakotoson and Rakotondrajao, Corollary 61, p. 27](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=27)
without dividing by $X-1$.
-/

namespace MetaMathlibExt
namespace FixedPointExclusion

open Equiv Polynomial

private def ins {n : ℕ} (a : Fin (n + 1)) (e : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  e.extendDomain (finSuccAboveEquiv a)

private lemma ins_self {n : ℕ} (a : Fin (n + 1)) (e : Perm (Fin n)) : ins a e a = a :=
  e.extendDomain_apply_not_subtype _ (not_not_intro rfl)

private lemma ins_other {n : ℕ} (a : Fin (n + 1)) (e : Perm (Fin n)) (i : Fin n) :
    ins a e (a.succAbove i) = a.succAbove (e i) :=
  e.extendDomain_apply_image (finSuccAboveEquiv a) i

private noncomputable def insEquiv {n : ℕ} (a : Fin (n + 1)) :
    Perm (Fin n) ≃ {g : Perm (Fin (n + 1)) // g a = a} := by
  refine Equiv.ofBijective (fun e ↦ ⟨ins a e, ins_self a e⟩) ⟨?_, ?_⟩
  · intro e f h; apply Equiv.ext; intro i
    apply a.succAbove_right_injective
    simpa only [ins_other] using congrArg (fun g : {g : Perm (Fin (n + 1)) // g a = a} ↦
      g.val (a.succAbove i)) h
  · rintro ⟨g, hg⟩
    have h : ∀ i, g i ≠ a ↔ i ≠ a := fun i ↦ by rw [← hg, g.injective.ne_iff, hg]
    let E := finSuccAboveEquiv a
    let e := E.symm.permCongr (g.subtypePerm h)
    refine ⟨e, Subtype.ext (Equiv.ext fun i ↦ Fin.succAboveCases a (by simp [ins_self, hg])
      (fun j ↦ ?_) i)⟩
    rw [ins_other]
    exact congrArg Subtype.val (E.apply_symm_apply (g.subtypePerm h (E j)))

private lemma ins_cycles {n : ℕ} (a : Fin (n + 1)) (e : Perm (Fin n)) :
    cycleQuotientCount (ins a e) = cycleQuotientCount e + 1 := by
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Perm.card_fixedPoints, Perm.card_fixedPoints]
  simp only [ins, Perm.cycleType_extendDomain, Fintype.card_fin]
  have h := e.sum_cycleType_le; simp only [Fintype.card_fin] at h; omega

private lemma ins_exc {n : ℕ} (a : Fin (n + 1)) (e : Perm (Fin n)) :
    excedanceCount (n + 1) (ins a e) = excedanceCount n e := by
  rw [excedanceCount_eq_sum, Fin.sum_univ_succAbove _ a]
  simp [ins_self, ins_other, excedanceCount_eq_sum]

-- No fixed point in the half-open interval [s,s+t); positions below s are separated.
private def good (s t : ℕ) {n : ℕ} (e : Perm (Fin n)) : Prop :=
  FirstPointsInDistinctCycles s n e ∧ ∀ i : Fin n, s ≤ i.val → i.val < s + t → e i ≠ i

private lemma ins_good {s t n : ℕ} (a : Fin (n + 1)) (ha : a.val = s + t) (e : Perm (Fin n)) :
    good s t (ins a e) ↔ good s t e := by
  have skip (i : Fin n) (hi : i.val < s + t) : a.succAbove i = i.castSucc :=
    a.succAbove_of_castSucc_lt i (by change i.val < a.val; omega)
  have sc (i j : Fin n) : (ins a e).SameCycle (a.succAbove i) (a.succAbove j) ↔ e.SameCycle i j :=
    @Perm.sameCycle_extendDomain _ _ e i j (· ≠ a) _ (finSuccAboveEquiv a)
  have small (i : Fin (n + 1)) (hi : i.val < s + t) : i.val < n := by have := a.isLt; omega
  constructor
  · rintro ⟨hd, hf⟩; constructor
    · intro i j hi hj hij
      have h := hd (a.succAbove i) (a.succAbove j) (by simpa [skip i (by omega)] using hi)
        (by simpa [skip j (by omega)] using hj) ((sc i j).mpr hij)
      exact a.succAbove_right_injective h
    · intro i hi hj he
      apply hf (a.succAbove i) (by simpa [skip i hj] using hi) (by simpa [skip i hj] using hj)
      rw [ins_other, he]
  · rintro ⟨hd, hf⟩; constructor
    · intro i j hi hj hij
      let u : Fin n := ⟨i.val, small i (by omega)⟩
      let v : Fin n := ⟨j.val, small j (by omega)⟩
      have hu : a.succAbove u = i := (skip u (by dsimp [u]; omega)).trans (Fin.ext rfl)
      have hv : a.succAbove v = j := (skip v (by dsimp [v]; omega)).trans (Fin.ext rfl)
      rw [← hu, ← hv] at hij
      exact hu.symm.trans ((congrArg a.succAbove (hd u v hi hj ((sc u v).mp hij))).trans hv)
    · intro i hi hj he
      let u : Fin n := ⟨i.val, small i hj⟩
      have hu : a.succAbove u = i := (skip u hj).trans (Fin.ext rfl)
      rw [← hu, ins_other] at he
      exact hf u hi hj (a.succAbove_right_injective he)

private noncomputable abbrev weight {R : Type*} [CommRing R] {n : ℕ} (x q : R) (e : Perm (Fin n)) :=
  x ^ excedanceCount n e * q ^ cycleQuotientCount e

private noncomputable def total {R : Type*} [CommRing R] (x q : R) (s t n : ℕ) : R := by
  classical
  exact ∑ e : Perm (Fin n), if good s t e then weight x q e else 0

private lemma step {R : Type*} [CommRing R] (x q : R) (s t n : ℕ) (hn : s + t ≤ n) :
    total x q s (t + 1) (n + 1) = total x q s t (n + 1) - q * total x q s t n := by
  classical
  let a : Fin (n + 1) := ⟨s + t, by omega⟩
  have rule (g : Perm (Fin (n + 1))) : good s (t + 1) g ↔ good s t g ∧ g a ≠ a := by
    constructor
    · rintro ⟨hd, hf⟩
      exact ⟨⟨hd, fun i hi hj ↦ hf i hi (by omega)⟩,
        hf a (by dsimp [a]; omega) (by dsimp [a]; omega)⟩
    · rintro ⟨⟨hd, hf⟩, ha⟩; refine ⟨hd, fun i hi hj ↦ ?_⟩
      by_cases hit : i = a
      · simpa only [hit] using ha
      · have hne : i.val ≠ s + t := fun h ↦ hit (Fin.ext h)
        exact hf i hi (by omega)
  let w (g : Perm (Fin (n + 1))) := if good s t g then weight x q g else 0
  have fixed : (∑ g : {g : Perm (Fin (n + 1)) // g a = a}, w g.val) = q * total x q s t n := by
    rw [← (insEquiv a).sum_comp, total, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    change (if good s t (ins a e) then weight x q (ins a e) else 0) = _
    rw [ins_good a rfl]
    by_cases he : good s t e
    · simp only [he, ite_true, weight, ins_exc, ins_cycles, pow_succ]; ring
    · simp [he]
  rw [eq_sub_iff_add_eq, ← fixed]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun g : Perm (Fin (n + 1)) ↦ g a = a))
    (fun _ ↦ by simp) w, Finset.sum_filter, total, total, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  by_cases hg : good s t e <;> by_cases hf : e a = a <;> simp [rule, w, hg, hf]

private lemma initial (s d : ℕ) :
    (X - 1 : ℤ[X]) * total X (-((s : ℤ[X]) + 1)) s 0 (d + s) =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s *
        (X * ((s : ℤ[X]) * (X - 1)) ^ d - (((s : ℤ[X]) + 1) * (X - 1)) ^ d) := by
  classical
  have e : total X (-((s : ℤ[X]) + 1)) s 0 (d + s) =
      ∑ g ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (d + s)),
        X ^ excedanceCount (d + s) g * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount g := by
    simp only [total, Finset.sum_filter, weight]
    apply Finset.sum_congr rfl; intro g _
    have aux : ∀ i : Fin (d + s), s ≤ i.val → i.val < s → g i ≠ i :=
      fun _ h₁ h₂ ↦ (h₂.not_ge h₁).elim
    have iff : good s 0 g ↔ FirstPointsInDistinctCycles s (d + s) g :=
      ⟨And.left, fun h ↦ ⟨h, aux⟩⟩
    by_cases hg : good s 0 g
    · simp only [ite_eq_left hg, ite_eq_left (iff.mp hg)]
    · simp only [ite_eq_right hg, ite_eq_right (mt iff.mpr hg)]
  rw [e]; cases d with
  | zero =>
    simp only [pow_zero, mul_one]
    have hc : cycleQuotientCount (1 : Perm (Fin s)) = s :=
      (cycleQuotientCount_one (α := Fin s)).trans (Fintype.card_fin s)
    have only_id : Finset.univ.filter (FirstPointsInDistinctCycles s s) = {1} := by
      ext g; simp [firstPoints_all_iff]
    rw [Nat.zero_add, only_id, Finset.sum_singleton, hc]
    have h0 : excedanceCount s (1 : Perm (Fin s)) = 0 := by simp [excedanceCount]
    rw [h0, pow_zero, one_mul, neg_pow]; ring
  | succ k =>
    rw [firstPoints_excedance_cycle_sum_neg_succ X (k + 1) s (by omega)]
    simp only [Nat.add_one_sub_one, mul_pow, pow_succ (X - 1 : ℤ[X]) k]; ring

private lemma closed (s t d : ℕ) :
    (X - 1 : ℤ[X]) * total X (-((s : ℤ[X]) + 1)) s t (d + t + s) =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s *
        (X * ((s : ℤ[X]) * (X - 1)) ^ d * ((s : ℤ[X]) * X + 1) ^ t -
          (((s : ℤ[X]) + 1) * (X - 1)) ^ d * (((s : ℤ[X]) + 1) * X) ^ t) := by
  induction t generalizing d with
  | zero => simpa using initial s d
  | succ t ih =>
    rw [show d + (t + 1) + s = (d + t + s) + 1 by omega, step X _ s t _ (by omega)]
    have next := ih (d + 1); rw [show d + 1 + t + s = d + t + s + 1 by omega] at next
    rw [mul_sub, mul_left_comm (X - 1) _ _, next, ih]
    simp only [pow_succ]; ring

end FixedPointExclusion

open Polynomial FixedPointExclusion in
/-- **Signed excedance–cycle sum over s-fixed-points permutations, cycle weight -s-1.** Let
$s \le n$ be natural numbers. Call a permutation $\sigma$ of $\{0, \dots, n-1\}$ an
$s$-fixed-points permutation if every fixed point of $\sigma$ is less than $s$ and any two points
less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$ for the number of $i$
with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles of $\sigma$, fixed points included.
Then, summing over the $s$-fixed-points permutations $\sigma$ of $\{0, \dots, n-1\}$, the sum
$S = \sum_{\sigma} x^{e(\sigma)} (-s-1)^{c(\sigma)}$ in the polynomial ring $\mathbb{Z}[x]$
satisfies
$$(x - 1) S = (-1)^s (s+1)^s \left(x (s x + 1)^{n-s} - (s+1)^{n-s} x^{n-s}\right).$$

This is the paper's formula with the denominator $x - 1$ cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 61 (`jis-2025-25.5.7-cor-61`). -/
public theorem fixedPointsPerm_excedance_cycle_sum_neg_succ (n s : ℕ) (hn : s ≤ n) :
    (X - 1 : ℤ[X]) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
            (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
          X ^ excedanceCount n σ * (-((s : ℤ[X]) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : ℤ[X]) + 1) ^ s *
        (X * ((s : ℤ[X]) * X + 1) ^ (n - s) - ((s : ℤ[X]) + 1) ^ (n - s) * X ^ (n - s)) := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have H := closed s t 0
  simp only [Nat.zero_add, pow_zero, mul_one, one_mul, mul_pow, Nat.add_sub_cancel_right] at H ⊢
  convert H using 2
  rw [total, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro g _
  have eq : ((∀ i : Fin (t + s), g i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s (t + s) g) ↔
      good s t g := by
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h', fun i hi _ e ↦ (h i e).not_ge hi⟩
    · rintro ⟨h, h'⟩; refine ⟨fun i e ↦ ?_, h⟩
      by_contra! hs
      exact h' i hs (by have := i.isLt; omega) e
  simp only [eq, weight]

end MetaMathlibExt
