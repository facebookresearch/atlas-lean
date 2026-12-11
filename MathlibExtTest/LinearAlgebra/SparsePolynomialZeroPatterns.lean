/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SparsePolynomialZeroPatterns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sharp polynomial zero-pattern counts

Over the rationals the polynomials $X$ and $X-1$ realize two singleton supports and one larger
support. Over the two-element field the coordinate polynomials in two variables realize all
four subsets. Both examples attain the bound for supports of weight at most one.
-/

open MvPolynomial Finset

namespace SparsePattern

private abbrev P (K : Type*) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

private def Realized {K : Type*} [Field K] {n h : ℕ} (f : Fin h → P K n)
    (S : Finset (Fin h)) : Prop :=
  ∃ u : Fin n → K, ∀ j, j ∈ S ↔ MvPolynomial.eval u (f j) ≠ 0

/- Two rational affine polynomials with distinct roots: `X` and `X - 1`. -/
private noncomputable def affinePair (j : Fin 2) : P ℚ 1 :=
  if j = 0 then X 0 else X 0 - 1

private theorem affinePair_totalDegree_le (j : Fin 2) : (affinePair j).totalDegree ≤ 1 := by
  unfold affinePair
  split
  · simp
  · exact (totalDegree_sub _ _).trans (by simp)

/- At an arbitrary rational point, the support is determined by whether its coordinate
is zero, one, or neither. -/
private theorem affinePair_support_iff (u : Fin 1 → ℚ) (s : Finset (Fin 2)) :
    (∀ j, j ∈ s ↔ eval u (affinePair j) ≠ 0) ↔
      s = (if u 0 = 0 then {1} else if u 0 = 1 then {0} else univ) := by
  have hs (j : Fin 2) :
      j ∈ (if u 0 = 0 then {1} else if u 0 = 1 then {0} else univ : Finset (Fin 2)) ↔
        eval u (affinePair j) ≠ 0 := by
    by_cases h₀ : u 0 = 0
    · fin_cases j <;> simp [affinePair, h₀]
    · by_cases h₁ : u 0 = 1
      · fin_cases j <;> simp [affinePair, h₁]
      · fin_cases j <;> simp [affinePair, h₀, h₁, sub_ne_zero]
  constructor
  · intro h
    exact Finset.ext fun j => (h j).trans (hs j).symm
  · rintro rfl
    exact hs

private theorem affinePair_support_one :
    ∀ j : Fin 2, j ∈ ({0} : Finset (Fin 2)) ↔ eval (fun _ => 1) (affinePair j) ≠ 0 :=
  (affinePair_support_iff (fun _ => 1) {0}).2 (by norm_num)

private theorem affinePair_support_zero :
    ∀ j : Fin 2, j ∈ ({1} : Finset (Fin 2)) ↔ eval (fun _ => 0) (affinePair j) ≠ 0 :=
  (affinePair_support_iff (fun _ => 0) {1}).2 (by norm_num)

private theorem affinePair_support_two :
    ∀ j : Fin 2, j ∈ (univ : Finset (Fin 2)) ↔ eval (fun _ => 2) (affinePair j) ≠ 0 :=
  (affinePair_support_iff (fun _ => 2) univ).2 (by norm_num)

/- The singletons are attained at one and zero respectively; two attains the full support. -/
private theorem realized_affinePair_iff (s : Finset (Fin 2)) :
    Realized affinePair s ↔ s = {0} ∨ s = {1} ∨ s = univ := by
  constructor
  · rintro ⟨u, hu⟩
    rw [affinePair_support_iff] at hu
    split at hu
    · exact Or.inr (Or.inl hu)
    · split at hu
      · exact Or.inl hu
      · exact Or.inr (Or.inr hu)
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun _ => 1, affinePair_support_one⟩
    · exact ⟨fun _ => 0, affinePair_support_zero⟩
    · exact ⟨fun _ => 2, affinePair_support_two⟩

private theorem not_realized_affinePair_empty : ¬ Realized affinePair ∅ := by
  rw [realized_affinePair_iff]
  decide

private theorem affinePair_sparse_supports :
    {s : Finset (Fin 2) | s.card ≤ 1 ∧ Realized affinePair s} = {{0}, {1}} := by
  ext s
  simp only [Set.mem_ofPred_eq, realized_affinePair_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, h | h | rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · simp at hc
  · rintro (rfl | rfl) <;> simp

private theorem affinePair_sparse_ncard :
    {s : Finset (Fin 2) | s.card ≤ 1 ∧ Realized affinePair s}.ncard = 2 := by
  rw [affinePair_sparse_supports, Set.ncard_pair (by decide)]

private theorem affinePair_ncard : {s : Finset (Fin 2) | Realized affinePair s}.ncard = 3 := by
  have h : {s : Finset (Fin 2) | Realized affinePair s} = {{0}, {1}, univ} := by
    ext s
    exact realized_affinePair_iff s
  rw [h, Set.ncard_insert_of_notMem (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide), Set.ncard_pair (by decide)]

/- The binomial bound is attained with the cutoff and strictly exceeded without it. -/
private theorem affinePair_sharp :
    {s : Finset (Fin 2) | s.card ≤ 1 ∧ Realized affinePair s}.ncard = (1 + 1 * 1).choose 1 ∧
      (1 + 1 * 1).choose 1 < {s : Finset (Fin 2) | Realized affinePair s}.ncard := by
  rw [affinePair_sparse_ncard, affinePair_ncard]
  decide

-- Instantiate the general theorem at the same parameters as the independent sharpness check.
example : {s : Finset (Fin 2) | s.card ≤ 1 ∧ Realized affinePair s}.ncard ≤ 2 :=
  MvPolynomial.ncard_sparse_eval_patterns_le_choose (m := 1) affinePair affinePair_totalDegree_le

end SparsePattern

namespace BinaryPattern

open MvPolynomial

private noncomputable abbrev family (j : Fin 2) : MvPolynomial (Fin 2) (ZMod 2) := X j

-- A binary input realizes any prescribed subset: take its characteristic function.
private lemma realizes (s : Finset (Fin 2)) :
    ∃ u : Fin 2 → ZMod 2, ∀ j, j ∈ s ↔ eval u (family j) ≠ 0 := by
  refine ⟨fun j ↦ if j ∈ s then 1 else 0, fun j ↦ ?_⟩
  by_cases h : j ∈ s <;> simp [family, h]

-- Among the four realizable patterns exactly the empty set and two singletons have weight ≤ 1.
private lemma binary_count :
    ({s : Finset (Fin 2) | s.card ≤ 1 ∧
      ∃ u : Fin 2 → ZMod 2, ∀ j, j ∈ s ↔ eval u (family j) ≠ 0}).ncard = 3 := by
  have h : {s : Finset (Fin 2) | s.card ≤ 1 ∧
      ∃ u : Fin 2 → ZMod 2, ∀ j, j ∈ s ↔ eval u (family j) ≠ 0} =
      {s : Finset (Fin 2) | s.card ≤ 1} := by
    ext s
    exact ⟨And.left, fun hs ↦ ⟨hs, realizes s⟩⟩
  rw [h, Set.ncard_eq_toFinset_card']
  decide

end BinaryPattern
