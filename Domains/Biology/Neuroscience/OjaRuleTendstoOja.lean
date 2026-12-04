/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Convergence of the averaged Oja rule

The averaged Oja vector field, its solutions, the simple top eigenvector condition, and
convergence to the top eigenvector with the sign of the initial projection.

Sources: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol. 15
(1982) 267–273; E. Oja and J. Karhunen, "On stochastic approximation of the eigenvectors and
eigenvalues of the expectation of a random matrix", J. Math. Anal. Appl. 106 (1985) 69–84.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.OjaRuleWanted

open Matrix Filter Topology

variable {n : ℕ}

/-- The **averaged Oja vector field** `F(z) = C z - (zᵀ C z) z`. -/
def ojaField (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ z - (z ⬝ᵥ C *ᵥ z) • z

/-- `z` solves the averaged Oja ODE `z' = C z - (zᵀ C z) z` for all times `t ≥ 0`. -/
def IsOjaSolution (C : Matrix (Fin n) (Fin n) ℝ) (z : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt z (ojaField C (z t)) t

/-- `c` is a unit eigenvector for a **simple top eigenvalue** `λ₁ > 0` of `C`: `C c = λ₁ c`,
`c ⬝ᵥ c = 1`, every eigenvector for `λ₁` is a multiple of `c`, and every eigenvalue of `C` is at
most `λ₁`. -/
structure IsTopEigenvector (C : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (c : Fin n → ℝ) : Prop where
  pos : 0 < lam
  mulVec_eq : C *ᵥ c = lam • c
  unit : c ⬝ᵥ c = 1
  simple : ∀ v : Fin n → ℝ, C *ᵥ v = lam • v → ∃ a : ℝ, v = a • c
  le : ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → C *ᵥ v = μ • v → μ ≤ lam

private theorem diagonal_integrating_factor {n : ℕ} (mu : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (q : ℝ → ℝ) (hq : Continuous q)
    (hx : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i)
      ((mu i - q t) * x t i) t)
    (hqx : ∀ t, 0 ≤ t → q t = ∑ i, mu i * (x t i) ^ 2) :
    ∃ m : ℝ → ℝ, (∀ t, 0 < m t) ∧
      (∀ t, 0 ≤ t → ∀ i, m t * x t i = x 0 i * Real.exp (mu i * t)) ∧
      (∀ t, 0 ≤ t → (m t) ^ 2 =
        1 + ∑ i, (x 0 i) ^ 2 * (Real.exp (2 * mu i * t) - 1)) := by
  let Q : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, q s
  have hQ (t : ℝ) : HasDerivAt Q (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  let m : ℝ → ℝ := fun t => Real.exp (Q t)
  have hm (t : ℝ) : HasDerivAt m (m t * q t) t := (hQ t).exp
  have hm0 : m 0 = 1 := by simp [m, Q]
  have hlin (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
      m t * x t i = x 0 i * Real.exp (mu i * t) := by
    let f : ℝ → ℝ := fun s => Real.exp (-(mu i * s)) * m s * x s i
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f 0 s := by
      have he := ((hasDerivAt_id s).const_mul (mu i)).neg.exp
      convert (he.mul (hm s)).mul (hx s hs i) using 1
      · ext r; rfl
      · dsimp; ring
    have hf : f t = f 0 := by
      refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ ht (le_refl 0)
      intro s hs
      simpa using (hd s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Ici (0 : ℝ) s hs)
    have hexp : Real.exp (mu i * t) * Real.exp (-(mu i * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hf' : Real.exp (-(mu i * t)) * m t * x t i = x 0 i := by
      simpa [f, hm0] using hf
    calc m t * x t i = Real.exp (mu i * t) *
        (Real.exp (-(mu i * t)) * m t * x t i) := by rw [← mul_assoc, ← mul_assoc, hexp, one_mul]
      _ = x 0 i * Real.exp (mu i * t) := by rw [hf', mul_comm]
  refine ⟨m, fun t => Real.exp_pos _, hlin, ?_⟩
  intro t ht
  let f : ℝ → ℝ := fun s => (m s) ^ 2 -
    ∑ i, (x 0 i) ^ 2 * (Real.exp (2 * mu i * s) - 1)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f 0 s := by
    have he (i : Fin n) : HasDerivAt
        (fun r => (x 0 i) ^ 2 * (Real.exp (2 * mu i * r) - 1))
        ((x 0 i) ^ 2 * (Real.exp (2 * mu i * s) * (2 * mu i))) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * mu i)).exp.sub_const 1).const_mul ((x 0 i) ^ 2)
    convert ((hm s).pow 2).sub (HasDerivAt.fun_sum (fun i _ => he i)) using 1
    symm
    simp only [hqx s hs, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_eq_zero]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have heq : Real.exp (2 * mu i * s) = (Real.exp (mu i * s)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    calc 2 * m s * (m s * (mu i * x s i ^ 2)) = 2 * mu i * (m s * x s i) ^ 2 := by ring
      _ = (x 0 i) ^ 2 * ((Real.exp (mu i * s)) ^ 2 * (2 * mu i)) := by rw [hlin s hs i]; ring
  have hf : f t = f 0 := by
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) ?_ ht (le_refl 0)
    intro s hs
    simpa using (hd s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici (0 : ℝ) s hs)
  have : (m t) ^ 2 - ∑ i, (x 0 i) ^ 2 * (Real.exp (2 * mu i * t) - 1) = 1 := by
    simpa [f, hm0] using hf
  linarith

private theorem diagonal_limit {n : ℕ} (mu : Fin n → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hle : ∀ i, mu i ≤ lam) (x : ℝ → Fin n → ℝ) (m : ℝ → ℝ)
    (hm : ∀ t, 0 < m t)
    (hx : ∀ t, 0 ≤ t → ∀ i, m t * x t i = x 0 i * Real.exp (mu i * t))
    (hmsq : ∀ t, 0 ≤ t → (m t) ^ 2 =
      1 + ∑ i, (x 0 i) ^ 2 * (Real.exp (2 * mu i * t) - 1))
    (v : Fin n → ℝ) (hv : ∀ i, v i = if mu i = lam then x 0 i else 0)
    (hpos : 0 < ∑ i, (v i) ^ 2) :
    Tendsto x atTop (𝓝 ((Real.sqrt (∑ i, (v i) ^ 2))⁻¹ • v)) := by
  classical
  let e : ℝ → ℝ := fun t => Real.exp (-lam * t)
  let E : Fin n → ℝ → ℝ := fun i t => Real.exp ((mu i - lam) * t)
  have he : Tendsto e atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam))
  have hE (i : Fin n) : Tendsto (E i) atTop (𝓝 (if mu i = lam then 1 else 0)) := by
    by_cases hi : mu i = lam
    · simp [E, hi]
    · rw [ite_eq_right hi]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (lt_of_le_of_ne (hle i) hi)))
  have heE (t : ℝ) (i : Fin n) : e t * Real.exp (mu i * t) = E i t := by
    rw [← Real.exp_add]; congr 1; ring
  let A : ℝ → ℝ := fun t => (e t) ^ 2 +
    ∑ i, (x 0 i) ^ 2 * ((E i t) ^ 2 - (e t) ^ 2)
  have hA (t : ℝ) (ht : 0 ≤ t) : (m t * e t) ^ 2 = A t := by
    rw [mul_pow, hmsq t ht]
    dsimp [A]
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hexp : Real.exp (2 * mu i * t) = (Real.exp (mu i * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp, ← heE t i]
    ring
  have hAlim : Tendsto A atTop (𝓝 (∑ i, (v i) ^ 2)) := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ =>
      ((hE i).pow 2 |>.sub (he.pow 2)).const_mul ((x 0 i) ^ 2))
    have h := (he.pow 2).add hs
    convert h using 1
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : mu i = lam <;> simp [hv i, hi]
  have hmlim : Tendsto (fun t => m t * e t) atTop (𝓝 (Real.sqrt (∑ i, (v i) ^ 2))) := by
    apply hAlim.sqrt.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← hA t ht, Real.sqrt_sq (le_of_lt (mul_pos (hm t) (Real.exp_pos _)))]
  have hden : Real.sqrt (∑ i, (v i) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  apply tendsto_pi_nhds.mpr
  intro i
  have hnum : Tendsto (fun t => x 0 i * E i t) atTop (𝓝 (v i)) := by
    convert (hE i).const_mul (x 0 i) using 1
    by_cases hi : mu i = lam <;> simp [hv i, hi]
  have h := hnum.div hmlim hden
  have heq : (fun t => x 0 i * E i t / (m t * e t)) =ᶠ[atTop] fun t => x t i := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply (div_eq_iff (mul_pos (hm t) (Real.exp_pos _)).ne').mpr
    change x 0 i * E i t = x t i * (m t * e t)
    rw [← heE t i]
    calc x 0 i * (e t * Real.exp (mu i * t)) = e t * (x 0 i * Real.exp (mu i * t)) := by ring
      _ = x t i * (m t * e t) := by rw [← hx t ht i]; ring
  simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h.congr' heq

private theorem spectral_limit {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c)
    {z : ℝ → Fin n → ℝ} (hz : IsOjaSolution C z) (ha : z 0 ⬝ᵥ c ≠ 0) :
    Tendsto z atTop (𝓝 ((|z 0 ⬝ᵥ c|⁻¹ * (z 0 ⬝ᵥ c)) • c)) := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := hC.isHermitian.eigenvectorUnitary
  let mu : Fin n → ℝ := hC.isHermitian.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hdiag : Uᵀ * C * U = diagonal mu := by
    simpa [Unitary.conjStarAlgAut_star_apply, U, mu, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
      using hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hUC : Uᵀ * C = diagonal mu * Uᵀ := by
    calc Uᵀ * C = Uᵀ * C * (U * Uᵀ) := by rw [hU', Matrix.mul_one]
      _ = (Uᵀ * C * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal mu * Uᵀ := by rw [hdiag]
  have hCU : C * U = U * diagonal mu := by
    calc C * U = (U * Uᵀ) * (C * U) := by rw [hU', Matrix.one_mul]
      _ = U * (Uᵀ * C * U) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal mu := by rw [hdiag]
  have hdot (a b : Fin n → ℝ) : (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b) = a ⬝ᵥ b := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU', one_mulVec]
  let x : ℝ → Fin n → ℝ := fun t => Uᵀ *ᵥ z t
  let r : Fin n → ℝ := Uᵀ *ᵥ c
  have hr : ∀ i, mu i * r i = lam * r i := by
    have h : diagonal mu *ᵥ r = lam • r := by
      change diagonal mu *ᵥ (Uᵀ *ᵥ c) = lam • r
      rw [mulVec_mulVec, ← hUC, ← mulVec_mulVec, hc.mulVec_eq, mulVec_smul]
    intro i
    simpa only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h i
  have hrzero (i : Fin n) (hi : mu i ≠ lam) : r i = 0 := by
    have h : (mu i - lam) * r i = 0 := by nlinarith [hr i]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hi)
  have hrunit : r ⬝ᵥ r = 1 := (hdot c c).trans hc.unit
  let v : Fin n → ℝ := fun i => if mu i = lam then x 0 i else 0
  have hv : diagonal mu *ᵥ v = lam • v := by
    ext i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : mu i = lam <;> simp [v, hi]
  obtain ⟨a, hva⟩ := hc.simple (U *ᵥ v) (by
    rw [mulVec_mulVec, hCU, ← mulVec_mulVec, hv, mulVec_smul])
  have hvr : v = a • r := by
    have h := congrArg (fun w => Uᵀ *ᵥ w) hva
    simpa only [mulVec_mulVec, hU, one_mulVec, mulVec_smul] using h
  have hproj : a = z 0 ⬝ᵥ c := by
    calc a = v ⬝ᵥ r := by rw [hvr, smul_dotProduct, hrunit, smul_eq_mul, mul_one]
      _ = x 0 ⬝ᵥ r := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : mu i = lam <;> simp [v, hi, hrzero i]
      _ = z 0 ⬝ᵥ c := hdot (z 0) c
  have hvnorm : ∑ i, (v i) ^ 2 = (z 0 ⬝ᵥ c) ^ 2 := by
    calc ∑ i, (v i) ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, pow_two]
      _ = a ^ 2 := by
        rw [hvr, smul_dotProduct, dotProduct_smul, hrunit]
        simp [smul_eq_mul, pow_two]
      _ = (z 0 ⬝ᵥ c) ^ 2 := by rw [hproj]
  have hle (i : Fin n) : mu i ≤ lam := by
    have hcol : C *ᵥ (U *ᵥ Pi.single i 1) = mu i • (U *ᵥ Pi.single i 1) := by
      rw [mulVec_mulVec, hCU, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul]
      congr 1
      exact Pi.single_smul' i (mu i) (1 : ℝ)
    apply hc.le (mu i) (U *ᵥ Pi.single i 1) ?_ hcol
    intro hzero
    have h := congrArg (fun w => Uᵀ *ᵥ w) hzero
    rw [mulVec_mulVec, hU, one_mulVec, mulVec_zero] at h
    have hi := congrFun h i
    simp at hi
  let q : ℝ → ℝ := fun t => z (max t 0) ⬝ᵥ C *ᵥ z (max t 0)
  have hzc : Continuous (fun t => z (max t 0)) :=
    (show ContinuousOn z (Set.Ici 0) from fun t ht =>
      (hz t ht).continuousAt.continuousWithinAt).comp_continuous
      (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hq : Continuous q := by
    unfold q dotProduct
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i |>.comp hzc).mul
      (continuous_apply i |>.comp ((Matrix.mulVecLin C).continuous_of_finiteDimensional.comp hzc))
  have hqx (t : ℝ) (ht : 0 ≤ t) : q t = ∑ i, mu i * (x t i) ^ 2 := by
    change z (max t 0) ⬝ᵥ C *ᵥ z (max t 0) = _
    rw [max_eq_left ht, ← hdot (z t) (C *ᵥ z t)]
    change x t ⬝ᵥ (Uᵀ *ᵥ (C *ᵥ z t)) = _
    rw [mulVec_mulVec, hUC, ← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    change (∑ i, x t i * (mu i * x t i)) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hxd (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
      HasDerivAt (fun s => x s i) ((mu i - q t) * x t i) t := by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      (Matrix.mulVecLin Uᵀ).toContinuousLinearMap
    have hd := (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t
      (L.hasFDerivAt.comp_hasDerivAt t (hz t ht))
    convert hd using 1
    · ext s; rfl
    · change (mu i - q t) * x t i = (Uᵀ *ᵥ ojaField C (z t)) i
      rw [ojaField, mulVec_sub, mulVec_smul, mulVec_mulVec, hUC, ← mulVec_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
      change (mu i - q t) * x t i = mu i * x t i - (z t ⬝ᵥ C *ᵥ z t) * x t i
      dsimp [q]
      rw [max_eq_left ht]
      ring
  obtain ⟨m, hm, hmxi, hmsq⟩ := diagonal_integrating_factor mu x q hq hxd hqx
  have hxl := diagonal_limit mu lam hc.pos hle x m hm hmxi hmsq v (fun _ => rfl)
    (by rw [hvnorm]; exact sq_pos_of_ne_zero ha)
  have hl := ((Matrix.mulVecLin U).continuous_of_finiteDimensional.tendsto
    ((Real.sqrt (∑ i, (v i) ^ 2))⁻¹ • v)).comp hxl
  have hzx : (fun t => U *ᵥ x t) = z := by
    apply funext
    intro t
    dsimp [x]
    rw [mulVec_mulVec, hU', one_mulVec]
  simpa only [Function.comp_def, Matrix.mulVecLin_apply, hzx, mulVec_smul, hva, hproj, hvnorm,
    Real.sqrt_sq_eq_abs, smul_smul] using hl

/-- **Convergence of the averaged Oja rule** (Oja 1982). Let `C` be a real symmetric positive
semidefinite `n × n` matrix with a simple top eigenvalue `λ₁ > 0` and unit eigenvector `c`. Then
every solution `z` of `z' = C z - (zᵀ C z) z` on `[0, ∞)` with `z(0) ⬝ᵥ c > 0` converges to `c`,
and every solution with `z(0) ⬝ᵥ c < 0` converges to `-c`.

Source: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol.
15 (1982) 267–273. -/
public theorem tendsto_oja {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) :
    (0 < z 0 ⬝ᵥ c → Tendsto z atTop (𝓝 c)) ∧ (z 0 ⬝ᵥ c < 0 → Tendsto z atTop (𝓝 (-c))) := by
  constructor
  · intro h
    simpa only [abs_of_pos h, inv_mul_cancel₀ h.ne', one_smul]
      using spectral_limit hC hc hz h.ne'
  · intro h
    simpa only [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ h.ne,
      neg_one_smul] using spectral_limit hC hc hz h.ne

end WantedExt.Biology.Neuroscience.OjaRuleWanted
