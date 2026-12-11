/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import MathlibExt.Analysis.Calculus.SecondDifferential
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Sensitivity of the lifetime offspring matrix -/

@[expose] public section

open Filter Matrix ContinuousLinearMap
open scoped Matrix.Norms.Operator Topology

namespace PopulationGrowth

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem dFund {U : Mat n} (hu : IsUnit (1 - U)) :
    HasFDerivAt (fun X : Mat n => (1 - X)⁻¹) (mulLeftRight ℝ (Mat n) (1 - U)⁻¹ (1 - U)⁻¹) U := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at h
  convert! h.comp U ((hasFDerivAt_id U).const_sub 1) using 1
  · ext X i j
    simp [nonsing_inv_eq_ringInverse]
  · ext H i j
    change ((1 - U)⁻¹ * H * (1 - U)⁻¹) i j = -(↑hu.unit⁻¹ * (-H) * ↑hu.unit⁻¹) i j
    simp [Matrix.coe_units_inv]

/-- For any real stage-transition matrix `U` with `1 - U` invertible, the first differential
of its fundamental matrix `N = (1 - U)⁻¹` in a matrix direction `H` is `N H N`. The mixed
second differential in directions `H` and `K` is `N H N K N + N K N H N`.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (46), (48)–(54), doi:10.1111/2041-210X.12179.
The unvectorized mixed differential follows by the product rule. -/
theorem fundamental_variations (U : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit (1 - U))
    (H K : Matrix (Fin n) (Fin n) ℝ) :
    let N := (1 - U)⁻¹
    let fund := fun X : Matrix (Fin n) (Fin n) ℝ => (1 - X)⁻¹
    fderiv ℝ fund U H = N * H * N ∧ fderiv ℝ (fderiv ℝ fund) U H K =
      N * H * N * K * N + N * K * N * H * N := by
  let N := (1 - U)⁻¹
  let fund := fun X : Mat n => (1 - X)⁻¹
  change fderiv ℝ fund U H = _ ∧ fderiv ℝ (fderiv ℝ fund) U H K = _
  have d := dFund hu
  refine ⟨congrArg (fun L : Mat n →L[ℝ] Mat n => L H) d.fderiv, ?_⟩
  have reg : ContDiffAt ℝ 2 fund U := by
    have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit
    rw [hu.unit_spec] at h
    simpa [fund, nonsing_inv_eq_ringInverse, Function.comp_def] using
      h.comp U (contDiffAt_const.sub contDiffAt_id : ContDiffAt ℝ 2 (fun X : Mat n => 1 - X) U)
  have ee : (fun X => fderiv ℝ fund X K) =ᶠ[𝓝 U] fun X => fund X * K * fund X := by
    have hn : ∀ᶠ X : Mat n in 𝓝 U, IsUnit (1 - X) :=
      (continuous_const.sub continuous_id).continuousAt (Units.isOpen.mem_nhds hu)
    filter_upwards [hn] with X hx
    exact congrArg (fun L : Mat n →L[ℝ] Mat n => L K) (dFund hx).fderiv
  have left := (reg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.clm_apply
    (hasFDerivAt_const K U)
  have right := (d.mul_const' K).mul' d
  have q := congrArg (fun L : Mat n →L[ℝ] Mat n => L H)
    (left.fderiv.symm.trans (ee.fderiv_eq.trans right.fderiv))
  change (fderiv ℝ fund U) 0 + fderiv ℝ (fderiv ℝ fund) U H K =
    (N * K) * (N * H * N) + ((N * H * N) * K) * N at q
  simpa only [map_zero, zero_add, mul_assoc, add_comm, N] using q

/-- Holding the survival matrix (and hence its fundamental matrix `N`) fixed, the
lifetime-offspring matrix `F N` is linear in the fertility matrix `F`: its differential is
`H N` and its mixed second differential is zero for any fertility variations `H` and `K`.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (55)–(56), doi:10.1111/2041-210X.12179. -/
theorem fertility_variations (F N H K : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun X => X * N) F H = H * N ∧
      fderiv ℝ (fderiv ℝ (fun X => X * N)) F H K = 0 := by
  let L := (ContinuousLinearMap.mul ℝ (Mat n)).flip N
  change fderiv ℝ L F H = _ ∧ fderiv ℝ (fderiv ℝ L) F H K = _
  have d : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  erw [d, fderiv_const_apply]
  exact ⟨rfl, rfl⟩

private theorem sandwich_entry (X Y : Mat n) (i j a b : Fin n) (c : ℝ) :
    (X * Matrix.single i j c * Y) a b = X a i * c * Y j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro q _ hq
    simp [hq]
  · simp

/-- For fixed fertility `F` and an invertible `1 - U`, put `N = (1 - U)⁻¹`. At offspring stage
`a`, the mixed sensitivity of the diagonal next-generation entry `(F N)ₐₐ` to transition entries
`(i,j)` and `(k,l)` is `(FN)ₐᵢ Nⱼₖ Nₗₐ + (FN)ₐₖ Nₗᵢ Nⱼₐ`. This is an entry identity,
with no zero-row or positivity assumption on `F`; it makes no identification with the spectral
radius under these unrestricted hypotheses.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (46), (48)–(54) and (58),
doi:10.1111/2041-210X.12179. The entry formula is derived here by applying (58). -/
theorem single_stage_transition_hessian (F U : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnit (1 - U)) (a i j k l : Fin n) :
    let N := (1 - U)⁻¹
    fderiv ℝ (fderiv ℝ (fun X : Matrix (Fin n) (Fin n) ℝ => (F * (1 - X)⁻¹) a a)) U
        (Matrix.single i j 1) (Matrix.single k l 1) =
      (F * N) a i * N j k * N l a + (F * N) a k * N l i * N j a := by
  let N := (1 - U)⁻¹
  let fund := fun X : Mat n => (1 - X)⁻¹
  let entry := (Matrix.entryLinearMap ℝ ℝ a a).toContinuousLinearMap
  let D := entry.comp (ContinuousLinearMap.mul ℝ (Mat n) F)
  have reg : ContDiffAt ℝ 2 fund U := by
    have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit
    rw [hu.unit_spec] at h
    simpa [fund, nonsing_inv_eq_ringInverse, Function.comp_def] using
      h.comp U (contDiffAt_const.sub contDiffAt_id : ContDiffAt ℝ 2 (fun X : Mat n => 1 - X) U)
  have dD : fderiv ℝ (⇑D) = fun _ => D := funext fun _ => D.hasFDerivAt.fderiv
  change fderiv ℝ (fderiv ℝ (D ∘ fund)) U _ _ = _
  refine (SecondDifferential.comp_apply reg D.contDiff.contDiffAt _ _).trans ?_
  erw [dD, fderiv_const_apply]
  simp only [zero_apply, zero_add]
  have h := (fundamental_variations U hu (Matrix.single i j 1) (Matrix.single k l 1)).2
  change D (fderiv ℝ (fderiv ℝ fund) U _ _) = _
  erw [h, map_add]
  have term (i j k l : Fin n) : D (N * Matrix.single i j 1 * N * Matrix.single k l 1 * N) =
      (F * N) a i * N j k * N l a := by
    change (F * (N * Matrix.single i j 1 * N * Matrix.single k l 1 * N) : Mat n) a a = _
    simp only [← Matrix.mul_assoc, sandwich_entry, mul_one]
  exact congrArg₂ (· + ·) (term i j k l) (term k l i j)

/-- If offspring are produced only in stage zero, all rows of `F` except row zero vanish.
For matrices over any field, `(F N)₀₀` is a characteristic root, and every characteristic
root in that field is zero or this value. This includes the complex field and the case of a
zero selected entry; no positivity is assumed.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), pp. 478–479, single-offspring case preceding (58),
doi:10.1111/2041-210X.12179. -/
theorem single_offspring_roots {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (F N : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    (hf : ∀ i j, i ≠ 0 → F i j = 0) :
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := F * N
    (Matrix.charpoly R).IsRoot (R 0 0) ∧ ∀ z : 𝕜,
      (Matrix.charpoly R).IsRoot z → z = 0 ∨ z = R 0 0 := by
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := F * N
  have row (i j) (hi : i ≠ 0) : R i j = 0 := by simp [R, Matrix.mul_apply, hf i _ hi]
  have tri : R.IsUpperTriangular := by
    intro i j hj
    exact row i j (by rintro rfl; exact (Fin.not_lt_zero j) hj)
  have roots (z : 𝕜) : R.charpoly.IsRoot z ↔ ∃ i, z = R i i := by
    rw [Polynomial.IsRoot, Matrix.charpoly_of_isUpperTriangular R tri]
    simp [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨(roots _).mpr ⟨0, rfl⟩, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := (roots z).mp hz
  by_cases h : i = 0
  · exact Or.inr (h ▸ hi)
  · exact Or.inl (hi.trans (row i i h))

end PopulationGrowth
