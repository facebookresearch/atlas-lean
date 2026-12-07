/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Obtuse families of vectors

Let `c : ι → (n → R)` be a finite family of vectors over a linear ordered field `R` whose
distinct members have nonpositive dot products, `c i ⬝ᵥ c j ≤ 0` for `i ≠ j`, and let `w` be a
vector with `w ⬝ᵥ c i > 0` for every `i`. Then the family is linearly independent, and every
coefficient of `w` in it is positive.

## Main results

* `linearIndependent_of_dotProduct_nonpos`: the family `c` is linearly independent.
* `pos_of_sum_smul_eq_of_dotProduct_nonpos`: if `w = ∑ i, a i • c i`, then `a i > 0` for every
  `i`.
-/

@[expose] public section

open Finset

variable {ι n R : Type*} [Fintype ι] [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- `v ⬝ᵥ v ≥ 0`.
private theorem dotProduct_self_nonneg' (v : n → R) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/- For a family with nonpositive dot products between distinct members, the parts of a
combination with positive and with nonpositive coefficients have a nonnegative dot product. -/
private theorem dotProduct_pos_part_nonpos_part_nonneg {c : ι → (n → R)}
    (hc : ∀ i j, i ≠ j → c i ⬝ᵥ c j ≤ 0) (g : ι → R) :
    0 ≤ (∑ i ∈ univ.filter (fun i => 0 < g i), g i • c i) ⬝ᵥ
      ∑ j ∈ univ.filter (fun j => ¬ 0 < g j), g j • c j := by
  rw [sum_dotProduct]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [dotProduct_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hi hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have := hc i j hij
  have hgj : g j ≤ 0 := not_lt.1 hj
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hgj this]

omit [Fintype ι] in
/-- **An obtuse family with a common positive direction is linearly independent.** Let `R` be a
linear ordered field and `c : ι → (n → R)` a finite family of vectors with `c i ⬝ᵥ c j ≤ 0`
whenever `i ≠ j`, and suppose some vector `w` has `w ⬝ᵥ c i > 0` for every `i`. Then `c` is
linearly independent.

Source: derived here. -/
theorem linearIndependent_of_dotProduct_nonpos [Finite ι] {c : ι → (n → R)}
    (hc : ∀ i j, i ≠ j → c i ⬝ᵥ c j ≤ 0) {w : n → R} (hw : ∀ i, 0 < w ⬝ᵥ c i) :
    LinearIndependent R c := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set P := univ.filter (fun i => 0 < g i) with hP
  set N := univ.filter (fun i => ¬ 0 < g i) with hN
  set u := ∑ i ∈ P, g i • c i with hu
  set v := ∑ j ∈ N, g j • c j with hv
  have huv : u + v = 0 := by
    rw [hu, hv, hP, hN, Finset.sum_filter_add_sum_filter_not]
    exact hg
  have hpos := dotProduct_pos_part_nonpos_part_nonneg hc g
  rw [← hP, ← hN, ← hu, ← hv] at hpos
  have hvu : v = -u := eq_neg_of_add_eq_zero_right huv
  have huu : u ⬝ᵥ u = 0 := by
    rw [hvu, dotProduct_neg] at hpos
    exact le_antisymm (by linarith) (dotProduct_self_nonneg' u)
  have hu0 : u = 0 := dotProduct_self_eq_zero.1 huu
  have hv0 : v = 0 := by rw [hvu, hu0, neg_zero]
  -- the dot products with `w`
  have hwu : w ⬝ᵥ u = ∑ i ∈ P, g i * (w ⬝ᵥ c i) := by
    rw [hu, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have hwv : w ⬝ᵥ v = ∑ i ∈ N, g i * (w ⬝ᵥ c i) := by
    rw [hv, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  by_cases hgi : 0 < g i
  · exfalso
    have hiP : i ∈ P := by rw [hP]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgi⟩
    have : 0 < ∑ i ∈ P, g i * (w ⬝ᵥ c i) :=
      Finset.sum_pos (fun j hj => mul_pos (by simpa [hP] using hj) (hw j)) ⟨i, hiP⟩
    rw [← hwu, hu0, dotProduct_zero] at this
    exact lt_irrefl _ this
  · have hiN : i ∈ N := by rw [hN]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgi⟩
    have hzero : ∑ i ∈ N, g i * (w ⬝ᵥ c i) = 0 := by rw [← hwv, hv0, dotProduct_zero]
    have hterms := (Finset.sum_eq_zero_iff_of_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 (by simpa [hN] using hj)) (hw j).le).1 hzero i hiN
    exact (mul_eq_zero.1 hterms).resolve_right (hw i).ne'

/-- **Coefficients along an obtuse family with a common positive direction are positive.** Let
`R` be a linear ordered field and `c : ι → (n → R)` a finite family of vectors with
`c i ⬝ᵥ c j ≤ 0` whenever `i ≠ j`, and let `w` be a vector with `w ⬝ᵥ c i > 0` for every `i`. If
`w = ∑ i, a i • c i`, then `a i > 0` for every `i`.

Source: derived here. -/
theorem pos_of_sum_smul_eq_of_dotProduct_nonpos {c : ι → (n → R)}
    (hc : ∀ i j, i ≠ j → c i ⬝ᵥ c j ≤ 0) {w : n → R} (hw : ∀ i, 0 < w ⬝ᵥ c i) {a : ι → R}
    (ha : ∑ i, a i • c i = w) (f : ι) : 0 < a f := by
  classical
  set P := univ.filter (fun i => 0 < a i) with hP
  set N := univ.filter (fun i => ¬ 0 < a i) with hN
  set u := ∑ i ∈ P, a i • c i with hu
  set v := ∑ j ∈ N, a j • c j with hv
  have huv : u + v = w := by
    rw [hu, hv, hP, hN, Finset.sum_filter_add_sum_filter_not]
    exact ha
  have hpos := dotProduct_pos_part_nonpos_part_nonneg hc a
  rw [← hP, ← hN, ← hu, ← hv] at hpos
  have hwv : w ⬝ᵥ v = ∑ i ∈ N, a i * (w ⬝ᵥ c i) := by
    rw [hv, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have hwv_nonpos : w ⬝ᵥ v ≤ 0 := by
    rw [hwv]
    exact Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 (by simpa [hN] using hj)) (hw j).le
  have hwv_nonneg : 0 ≤ w ⬝ᵥ v := by
    rw [← huv, add_dotProduct]
    linarith [dotProduct_self_nonneg' v]
  -- every coefficient is nonnegative
  have hnonneg : ∀ i, 0 ≤ a i := by
    intro i
    by_contra hneg
    push Not at hneg
    have hiN : i ∈ N := by
      rw [hN]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.2 hneg.le⟩
    have hzero : ∑ i ∈ N, a i * (w ⬝ᵥ c i) = 0 := by
      rw [← hwv]
      exact le_antisymm hwv_nonpos hwv_nonneg
    have hterms := (Finset.sum_eq_zero_iff_of_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 (by simpa [hN] using hj)) (hw j).le).1 hzero i hiN
    rcases mul_eq_zero.1 hterms with h | h
    · exact (lt_irrefl _ (h ▸ hneg))
    · exact (hw i).ne' h
  -- a vanishing coefficient would make `w ⬝ᵥ c f` nonpositive
  refine lt_of_le_of_ne (hnonneg f) fun hf => ?_
  have hwf : w ⬝ᵥ c f = ∑ i, a i * (c i ⬝ᵥ c f) := by
    rw [← ha, sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have hle : ∑ i, a i * (c i ⬝ᵥ c f) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hif : i = f
    · rw [hif, ← hf, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg i) (hc i f hif)
  have := hw f
  linarith
