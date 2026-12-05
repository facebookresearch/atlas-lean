/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Lajmanovich–Yorke threshold for the multigroup SIS model: well-posedness and die-out

A population is divided into finitely many groups `ι`. With `I_i ∈ [0, 1]` the fraction of group
`i` that is infective, the multigroup SIS model of Lajmanovich and Yorke (1976), divided by the
group sizes, is the network Levins system of `Domains.Biology.Ecology.LevinsNetwork`,

  `I_i' = (1 - I_i) (C I)_i - e_i I_i`,

with a contact matrix `C ≥ 0` and recovery rates `e > 0` (`LevinsNetwork.field`,
`LevinsNetwork.IsSolution`) and persistence number `R₀ = ρ(C diag(e)⁻¹)`
(`LevinsNetwork.persistenceNumber`). This module proves two parts of the Lajmanovich–Yorke theorem
as restated by Hethcote and Yorke (1984, Section 3.1). The endemic case `R₀ > 1` remains the
wanted theorem `exists_endemic_of_one_lt_persistenceNumber` of
`WantedExt.Biology.Epidemiology.MultigroupSISThresholdWanted`.

## Main results

* `exists_unique_solution`: for `C ≥ 0` and `e > 0`, from every initial state in `[0, 1]ⁿ`
  there is a solution on `[0, ∞)`; it stays in `[0, 1]ⁿ`, and every solution with the same
  initial state agrees with it at every `t ≥ 0`.
* `tendsto_zero_of_persistenceNumber_le_one`: for `C ≥ 0` irreducible or a single group, `e > 0`
  and `R₀ ≤ 1`, every solution starting in `[0, 1]ⁿ` tends to `0`. The critical case `R₀ = 1` is
  included.

## Implementation notes

Existence applies `MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc` to the box `[0, 1]ⁿ`:
the field is polynomial, hence Lipschitz on the box, and points into it on its faces
(`I_i' = (C I)_i ≥ 0` where `I_i = 0`, and `I_i' = -e_i ≤ 0` where `I_i = 1`). Uniqueness is
Mathlib's `ODE_solution_unique_of_mem_Icc_right` on each interval `[0, T]`, since every solution
starting in the box stays there (`LevinsNetwork.IsSolution.mem_Icc`).

For `R₀ < 1` the die-out is `LevinsNetwork.tendsto_zero_of_lt_one`. For `R₀ = 1` there is a
vector `w > 0` with `∑_j w_j C_ji ≤ e_i w_i` for every group `i`. Take `w > 0` and `r ≥ 0` with
`∑_j w_j C_ji = r e_i w_i`: for irreducible `C`, the Perron–Frobenius left vector of
`LevinsNetwork.exists_perron_left`; for a single group `i`, `w = 1` and `r = C_ii / e_i`. In both
cases the Collatz–Wielandt bound (`LevinsNetwork.ofReal_le_spectralRadius_of_le_sum`) gives
`r ≤ ρ(C diag(e)⁻¹) = 1`. Along the field, `L(I) = ∑_j w_j I_j` changes at the rate
`∑_k (∑_j w_j C_jk - e_k w_k) I_k - ∑_j w_j I_j (C I)_j`, which is at most `0` on the box, so
LaSalle's invariance principle (`MathlibExt.Analysis.ODE.tendsto_of_lasalle_invariant`) applies
on the box. Where the rate vanishes, every `I_j (C I)_j` vanishes. Along a solution defined for
all real times in that set, `(I_j² e^{2 e_j t})' = 2 (1 - I_j) I_j (C I)_j e^{2 e_j t} = 0`, so
`I_j(0)² = I_j(-T)² e^{-2 e_j T} ≤ e^{-2 e_j T}` for every `T`, and `I_j(0) = 0`. So the largest
invariant subset of that set is `{0}`, and every solution starting in the box tends to `0`.

## References

* A. Lajmanovich and J. A. Yorke, *A deterministic model for gonorrhea in a nonhomogeneous
  population*, Math. Biosci. 28 (1976) 221–236.
* H. W. Hethcote and J. A. Yorke, *Gonorrhea Transmission Dynamics and Control*, Lecture Notes in
  Biomathematics 56, Springer (1984), Section 3.1, model [3.1] and Theorem 3.1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultigroupSISThreshold

open Filter Topology MathlibExt.Biology.Ecology
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The field on the box `[0, 1]ⁿ` -/

omit [DecidableEq ι] in
-- The field is polynomial, hence `C¹`.
private theorem contDiff_field (C : Matrix ι ι ℝ) (e : ι → ℝ) :
    ContDiff ℝ 1 (LevinsNetwork.field C e) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [LevinsNetwork.field, mulVec, dotProduct]
  fun_prop

omit [DecidableEq ι] in
-- The field is Lipschitz on the box `[0, 1]ⁿ`.
private theorem exists_lipschitzOnWith_field (C : Matrix ι ι ℝ) (e : ι → ℝ) :
    ∃ K, LipschitzOnWith K (LevinsNetwork.field C e) (Set.Icc (0 : ι → ℝ) 1) :=
  (contDiff_field C e).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1)
    isCompact_Icc

omit [DecidableEq ι] in
-- For `C ≥ 0` and `e ≥ 0`, there is a solution on `[0, ∞)` from every point of the box, with
-- values in the box: the field points into the box on its faces.
private theorem exists_solution {C : Matrix ι ι ℝ} {e : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, 0 ≤ e i) {I₀ : ι → ℝ} (hI₀ : I₀ ∈ Set.Icc (0 : ι → ℝ) 1) :
    ∃ I : ℝ → ι → ℝ, I 0 = I₀ ∧ (∀ t ∈ Set.Ici (0 : ℝ), I t ∈ Set.Icc (0 : ι → ℝ) 1) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt I (LevinsNetwork.field C e (I t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field C e
  refine MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc zero_le_one hK
    (fun y hy i => ⟨fun h0 => ?_, fun h1 => ?_⟩) 0 hI₀
  · rw [Pi.zero_apply] at h0
    simp only [LevinsNetwork.field, h0, sub_zero, one_mul, mul_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hC i j) (hy.1 j)
  · rw [Pi.one_apply] at h1
    simp only [LevinsNetwork.field, h1, sub_self, zero_mul, zero_sub, mul_one, neg_nonpos]
    exact he i

omit [DecidableEq ι] in
-- For `C ≥ 0` and `e ≥ 0`, two solutions from the same point of the box agree at every `t ≥ 0`.
private theorem eq_of_isSolution {C : Matrix ι ι ℝ} {e : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (he : ∀ i, 0 ≤ e i) {I J : ℝ → ι → ℝ} (hI : LevinsNetwork.IsSolution C e I)
    (hJ : LevinsNetwork.IsSolution C e J) (h0 : J 0 = I 0)
    (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) : J t = I t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field C e
  have hbox : ∀ {X : ℝ → ι → ℝ}, LevinsNetwork.IsSolution C e X →
      (∀ i, X 0 i ∈ Set.Icc (0 : ℝ) 1) → ∀ s, 0 ≤ s → X s ∈ Set.Icc (0 : ι → ℝ) 1 :=
    fun hX hX0 s hs => ⟨fun i => (hX.mem_Icc hC he hX0 hs i).1,
      fun i => (hX.mem_Icc hC he hX0 hs i).2⟩
  have hJ₀ : ∀ i, J 0 i ∈ Set.Icc (0 : ℝ) 1 := fun i => h0 ▸ hI₀ i
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => LevinsNetwork.field C e)
    (s := fun _ => Set.Icc (0 : ι → ℝ) 1) (fun _ _ => hK)
    (fun s hs => (hJ.hasDerivAt s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hJ.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hbox hJ hJ₀ s hs.1)
    (fun s hs => (hI.hasDerivAt s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hI.hasDerivAt s hs.1).hasDerivWithinAt) (fun s hs => hbox hI hI₀ s hs.1) h0
    ⟨ht, le_rfl⟩

/-! ### Global existence and uniqueness -/

omit [DecidableEq ι] in
/-- **Global existence and uniqueness.** Lajmanovich and Yorke (1976), as restated by Hethcote
and Yorke (1984, p. 27): on a finite index set `ι` of groups, let `C` be a contact matrix with
every `C_ij ≥ 0` and `e` recovery rates with every `e_i > 0` (for the multigroup SIS model,
`C_ij = λ_ij N_j / N_i` and `e_i = 1 / d_i`). For every initial state `I₀ ∈ [0, 1]ⁿ` there is a
solution `I` of `I' = LevinsNetwork.field C e I` on `[0, ∞)` (`LevinsNetwork.IsSolution C e I`)
with `I 0 = I₀`; it stays in `[0, 1]ⁿ`, and every solution `J` with `J 0 = I₀` agrees with `I`
for all `t ≥ 0`. This is the source's well-posedness without its continuous dependence on the
initial data, which is not stated here. -/
theorem exists_unique_solution (C : Matrix ι ι ℝ) (e : ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i)
    (I₀ : ι → ℝ) (hI₀ : ∀ i, I₀ i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ I : ℝ → ι → ℝ, I 0 = I₀ ∧ LevinsNetwork.IsSolution C e I ∧
      (∀ t, 0 ≤ t → ∀ i, I t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ J : ℝ → ι → ℝ, J 0 = I₀ → LevinsNetwork.IsSolution C e J → ∀ t, 0 ≤ t → J t = I t := by
  have he' : ∀ i, 0 ≤ e i := fun i => (he i).le
  obtain ⟨I, hI0, hIbox, hId⟩ :=
    exists_solution hC he' (I₀ := I₀) ⟨fun i => (hI₀ i).1, fun i => (hI₀ i).2⟩
  have hI : LevinsNetwork.IsSolution C e I := ⟨fun t ht => hId t ht⟩
  refine ⟨I, hI0, hI, fun t ht i => ⟨(hIbox t ht).1 i, (hIbox t ht).2 i⟩,
    fun J hJ0 hJ t ht => ?_⟩
  exact eq_of_isSolution hC he' hI hJ (hJ0.trans hI0.symm) (hI0 ▸ hI₀) ht

/-! ### Die-out at `R₀ ≤ 1` -/

-- At `R₀ = 1`, for irreducible `C` or a single group, some `w > 0` has `∑_j w_j C_ji ≤ e_i w_i`
-- for every group `i`.
private theorem exists_subinvariant [Nonempty ι] {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hirr : C.IsIrreducible ∨ Subsingleton ι) (he : ∀ i, 0 < e i)
    (hR : LevinsNetwork.persistenceNumber C e = 1) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, ∑ j, w j * C j i ≤ e i * w i := by
  obtain ⟨r, w, hr, hw, hrel⟩ : ∃ r : ℝ, ∃ w : ι → ℝ, 0 ≤ r ∧ (∀ i, 0 < w i) ∧
      ∀ i, ∑ j, w j * C j i = r * e i * w i := by
    rcases hirr with hirr | hsub
    · obtain ⟨r, w, hRr, hw, hrel⟩ := LevinsNetwork.exists_perron_left hirr he
      exact ⟨r, w, by linarith, hw, hrel⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨C i₀ i₀ / e i₀, fun _ => 1, div_nonneg (hC i₀ i₀) (he i₀).le, fun _ => one_pos,
        fun i => ?_⟩
      obtain rfl : i = i₀ := Subsingleton.elim i i₀
      rw [Fintype.sum_subsingleton _ i, div_mul_cancel₀ _ (he i).ne', one_mul, mul_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ := LevinsNetwork.ofReal_le_spectralRadius_of_le_sum hC he (fun i => (hw i).le)
    (fun h => (hw i₀).ne' (congrFun h i₀)) hr (fun i => (hrel i).ge)
  have hρ1 : spectralRadius ℂ ((C * (diagonal e)⁻¹).map (algebraMap ℝ ℂ)) = 1 :=
    (ENNReal.toReal_eq_one_iff _).1 hR
  rw [hρ1, ENNReal.ofReal_le_one] at hρ
  refine ⟨w, hw, fun i => ?_⟩
  rw [hrel i]
  nlinarith [mul_pos (he i) (hw i)]

omit [DecidableEq ι] in
-- For `w > 0` with `∑_j w_j C_ji ≤ e_i w_i` for every group `i`, and `x` in the box, the rate of
-- change `∑_j w_j f_j(x)` of `L = ∑_j w_j I_j` plus the nonnegative term `∑_j w_j x_j (C x)_j` is
-- at most `0`.
private theorem dotProduct_field_add_le {C : Matrix ι ι ℝ} {e w : ι → ℝ}
    (hwC : ∀ i, ∑ j, w j * C j i ≤ e i * w i) {x : ι → ℝ} (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) :
    w ⬝ᵥ LevinsNetwork.field C e x + w ⬝ᵥ (fun j => x j * (C *ᵥ x) j) ≤ 0 := by
  classical
  rw [LevinsNetwork.field_eq_sub_mulVec, dotProduct_sub, dotProduct_mulVec, sub_add_cancel]
  refine Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hx.1 k)
  rw [vecMul_sub, Pi.sub_apply, vecMul_diagonal, sub_nonpos, mul_comm]
  exact hwC k

omit [DecidableEq ι] in
-- For `C ≥ 0`, `w ≥ 0` and `x` in the box, `∑_j w_j x_j (C x)_j ≥ 0`.
private theorem dotProduct_crowding_nonneg {C : Matrix ι ι ℝ} {w : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) {x : ι → ℝ}
    (hx : x ∈ Set.Icc (0 : ι → ℝ) 1) : 0 ≤ w ⬝ᵥ (fun j => x j * (C *ᵥ x) j) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j)
    (mul_nonneg (hx.1 j) (Finset.sum_nonneg fun l _ => mul_nonneg (hC j l) (hx.1 l)))

omit [DecidableEq ι] in
-- If some `w > 0` has `∑_j w_j C_ji ≤ e_i w_i` for every group `i`, every solution starting in the
-- box tends to `0`, by LaSalle's invariance principle for `L = ∑_j w_j I_j` on the box.
private theorem tendsto_zero_of_subinvariant {C : Matrix ι ι ℝ} {e : ι → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (he : ∀ i, 0 < e i) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwC : ∀ i, ∑ j, w j * C j i ≤ e i * w i) {I : ℝ → ι → ℝ}
    (hI : LevinsNetwork.IsSolution C e I) (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto I atTop (𝓝 0) := by
  have he' : ∀ i, 0 ≤ e i := fun i => (he i).le
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field C e
  -- the linear function `L(x) = ∑_j w_j x_j`
  set V : (ι → ℝ) →L[ℝ] ℝ := ∑ j, w j • ContinuousLinearMap.proj j with hV_def
  have hV : ∀ x, V x = w ⬝ᵥ x := fun x => by
    simp [hV_def, dotProduct]
  -- where the rate of change of `L` vanishes on the box, every `x_j (C x)_j` vanishes
  have hZ : ∀ x, x ∈ Set.Icc (0 : ι → ℝ) 1 → V (LevinsNetwork.field C e x) = 0 →
      ∀ j, x j * (C *ᵥ x) j = 0 := by
    intro x hx h0 j
    have h1 := dotProduct_field_add_le hwC hx
    rw [← hV, h0, zero_add] at h1
    have h2 := le_antisymm h1 (dotProduct_crowding_nonneg hC (fun i => (hw i).le) hx)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le
      (mul_nonneg (hx.1 i) (Finset.sum_nonneg fun l _ => mul_nonneg (hC i l) (hx.1 l)))).1 h2 j
      (Finset.mem_univ j)
    exact (mul_eq_zero.1 h3).resolve_left (hw j).ne'
  -- the largest invariant subset of that set is `{0}`
  have hM : MathlibExt.Analysis.ODE.largestInvariantSubset (LevinsNetwork.field C e)
      {x | x ∈ Set.Icc (0 : ι → ℝ) 1 ∧ (fun _ => V) x (LevinsNetwork.field C e x) = 0} ⊆
      {0} := by
    intro x hx
    obtain ⟨φ, hφ, hφ0, hφA⟩ := MathlibExt.Analysis.ODE.isInvariant_largestInvariantSubset x hx
    have hφZ := fun t => MathlibExt.Analysis.ODE.largestInvariantSubset_subset (hφA t)
    refine Set.mem_singleton_iff.2 (funext fun j => ?_)
    -- `φ_j(t)² e^{2 e_j t}` is constant
    have hderiv : ∀ t, HasDerivAt (fun s => φ s j * φ s j * Real.exp (2 * e j * s)) 0 t := by
      intro t
      have hφj : HasDerivAt (fun s => φ s j) (LevinsNetwork.field C e (φ t) j) t :=
        hasDerivAt_pi.1 (hφ t) j
      have hexp : HasDerivAt (fun s => Real.exp (2 * e j * s))
          (Real.exp (2 * e j * t) * (2 * e j * 1)) t :=
        ((hasDerivAt_id' t).const_mul (2 * e j)).exp
      refine ((hφj.mul hφj).mul hexp).congr_deriv ?_
      have hprod := hZ (φ t) (hφZ t).1 (hφZ t).2 j
      have hfj : LevinsNetwork.field C e (φ t) j =
          (1 - φ t j) * (C *ᵥ φ t) j - e j * φ t j := rfl
      rw [Pi.mul_apply, hfj]
      linear_combination (2 * (1 - φ t j) * Real.exp (2 * e j * t)) * hprod
    have hconst : ∀ t, φ t j * φ t j * Real.exp (2 * e j * t) =
        φ 0 j * φ 0 j * Real.exp (2 * e j * 0) :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
        (fun s => (hderiv s).deriv) t 0
    -- so `x_j² ≤ e^{-2 e_j T}` for every `T`
    have hbound : ∀ T : ℝ, x j * x j ≤ Real.exp (-(2 * e j * T)) := by
      intro T
      have h := hconst (-T)
      rw [hφ0, mul_zero, Real.exp_zero, mul_one] at h
      have hφT := (hφZ (-T)).1
      have h0 : 0 ≤ φ (-T) j := hφT.1 j
      have h1 : φ (-T) j ≤ 1 := hφT.2 j
      have hsq : φ (-T) j * φ (-T) j ≤ 1 := by nlinarith
      have he2 : Real.exp (2 * e j * -T) = Real.exp (-(2 * e j * T)) := by ring_nf
      rw [he2] at h
      rw [← h]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
    have hlim : Tendsto (fun T : ℝ => Real.exp (-(2 * e j * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by linarith [he j] : 0 < 2 * e j))
    have hle : x j * x j ≤ 0 := ge_of_tendsto' hlim hbound
    exact mul_self_eq_zero.1 (le_antisymm hle (mul_self_nonneg _))
  -- LaSalle's invariance principle on the box
  refine MathlibExt.Analysis.ODE.tendsto_of_lasalle_invariant (V := fun x => V x)
    (V' := fun _ => V) isCompact_Icc hK ?_ (fun t ht => (hI.hasDerivAt t ht).hasDerivWithinAt)
    (fun t ht => ⟨fun i => (hI.mem_Icc hC he' hI₀ ht i).1, fun i => (hI.mem_Icc hC he' hI₀ ht i).2⟩)
    (fun x _ => V.hasFDerivAt) (fun x hx => ?_) hM
  · intro x hx
    obtain ⟨φ, hφ0, hφK, hφd⟩ := exists_solution hC he' hx
    exact ⟨φ, fun t ht => (hφd t ht).hasDerivWithinAt, hφ0, fun t ht => hφK t ht⟩
  · have h1 := dotProduct_field_add_le hwC hx
    have h2 := dotProduct_crowding_nonneg hC (fun i => (hw i).le) hx
    change V (LevinsNetwork.field C e x) ≤ 0
    rw [hV]
    linarith

/-- **Lajmanovich–Yorke theorem, die-out.** Theorem 3.1 of Hethcote and Yorke (1984), after
Lajmanovich and Yorke (1976): let the index set `ι` of groups be finite and nonempty, let `C` be a
contact matrix with every `C_ij ≥ 0` that is irreducible or has a single group, and let `e` be
recovery rates with every `e_i > 0`. If the persistence number satisfies
`R₀ = LevinsNetwork.persistenceNumber C e ≤ 1` (the critical case `R₀ = 1` included; equivalently
`s(A) ≤ 0` in Lajmanovich and Yorke's notation), then every solution `I` of
`LevinsNetwork.IsSolution C e I` with `I 0 ∈ [0, 1]ⁿ` tends to `0`. The source asks only that the
population cannot be split into two parts that do not contact each other. A single group cannot
be split even when `C = 0`, which `Matrix.IsIrreducible` excludes, since it asks for a path of
positive length from each group to itself. -/
theorem tendsto_zero_of_persistenceNumber_le_one [Nonempty ι] (C : Matrix ι ι ℝ)
    (e : ι → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hirr : C.IsIrreducible ∨ Subsingleton ι)
    (he : ∀ i, 0 < e i)
    (hR : LevinsNetwork.persistenceNumber C e ≤ 1) (I : ℝ → ι → ℝ)
    (hI : LevinsNetwork.IsSolution C e I) (hI₀ : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto I atTop (𝓝 0) := by
  rcases hR.lt_or_eq with hlt | heq
  · exact LevinsNetwork.tendsto_zero_of_lt_one hC he hlt hI hI₀
  · obtain ⟨w, hw, hwC⟩ := exists_subinvariant hC hirr he heq
    exact tendsto_zero_of_subinvariant hC he hw hwC hI hI₀

end Domains.Biology.Epidemiology.MultigroupSISThreshold
