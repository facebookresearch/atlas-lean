/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.OjaRuleTendstoOja
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.LinearAlgebra.Matrix.NegativeDefiniteHurwitz
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential stability of the principal eigenvector under the averaged Oja rule

Let `C` be a real symmetric positive semidefinite matrix with a simple top eigenvalue `λ₁ > 0`
and unit eigenvector `c`. For the averaged Oja ODE `z' = C z - (zᵀ C z) z`, the points `c` and
`-c` are exponentially stable: there are `δ, K, κ > 0` such that every solution on `[0, ∞)`
starting within `δ` of `c` (or of `-c`) stays within `K e^{-κ t}` times its initial distance.

## Main results

* `Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja.exponentially_stable_oja`: the
  exponential stability of `c` and `-c` for the averaged Oja ODE.

## Implementation notes

* The proof is derived here. The field vanishes at `±c` and its Jacobian there is
  `J = C - λ₁ I - 2 λ₁ c cᵀ`. Writing `x = a c + w` with `w ⊥ c`,
  `xᵀ J x = wᵀ (C - λ₁ I) w - 2 λ₁ a²`, which is negative for `x ≠ 0` because every eigenvalue
  of `C` is at most `λ₁` and the eigenvectors for `λ₁` are the multiples of `c`. So `J` is
  Hurwitz (`Matrix.isHurwitz_of_dotProduct_mulVec_neg`), and Lyapunov's indirect method
  (`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`) gives the
  decay. The point `-c` is a top unit eigenvector as well.

## References

* E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol. 15
  (1982) 267–273, read in a scan of the journal article: the Theorem on p. 270 and Eq. (8).
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja

open Matrix Filter Topology Asymptotics
open WantedExt.Biology.Neuroscience.OjaRuleWanted (ojaField IsOjaSolution IsTopEigenvector)

variable {n : ℕ}

-- `-c` is a top unit eigenvector whenever `c` is one.
private theorem isTopEigenvector_neg {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {c : Fin n → ℝ}
    (hc : IsTopEigenvector C lam c) : IsTopEigenvector C lam (-c) where
  pos := hc.pos
  mulVec_eq := by rw [mulVec_neg, hc.mulVec_eq, smul_neg]
  unit := by rw [neg_dotProduct, dotProduct_neg, neg_neg, hc.unit]
  simple v hv := by
    obtain ⟨a, ha⟩ := hc.simple v hv
    exact ⟨-a, by rw [ha, neg_smul_neg]⟩
  le := hc.le

-- For positive semidefinite, hence symmetric, `C`: `x ⬝ᵥ C *ᵥ y = y ⬝ᵥ C *ᵥ x`.
private theorem dotProduct_mulVec_comm {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (x y : Fin n → ℝ) : x ⬝ᵥ C *ᵥ y = y ⬝ᵥ C *ᵥ x := by
  have hT : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

-- `J = C - λ₁ I - 2 λ₁ c cᵀ`, the Jacobian of the Oja field at `c` when `C` is positive
-- semidefinite and `c` is a top unit eigenvector for `λ₁` (`hasFDerivAt_ojaField`).
private noncomputable def ojaJacobian (C : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  C - lam • 1 - (2 * lam) • vecMulVec c c

-- `J x = C x - λ₁ x - 2 λ₁ (c ⬝ᵥ x) c`.
private theorem ojaJacobian_mulVec (C : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (c x : Fin n → ℝ) :
    ojaJacobian C lam c *ᵥ x = C *ᵥ x - lam • x - (2 * lam * (c ⬝ᵥ x)) • c := by
  rw [ojaJacobian, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

-- The Oja field vanishes at a top unit eigenvector `c`.
private theorem ojaField_eq_zero {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {c : Fin n → ℝ}
    (hc : IsTopEigenvector C lam c) : ojaField C c = 0 := by
  simp only [ojaField, hc.mulVec_eq, dotProduct_smul, hc.unit, smul_eq_mul, mul_one, sub_self]

-- For positive semidefinite `C` and a top unit eigenvector `c` for `λ₁`, the Jacobian of the Oja
-- field at `c` is `C - λ₁ I - 2 λ₁ c cᵀ`.
private theorem hasFDerivAt_ojaField {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) :
    HasFDerivAt (ojaField C) (LinearMap.toContinuousLinearMap (toLin' (ojaJacobian C lam c)))
      c := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- The remainder, exactly.
  have hrem (h : Fin n → ℝ) : ojaField C (c + h) - ojaField C c -
      LinearMap.toContinuousLinearMap (toLin' (ojaJacobian C lam c)) h =
      -((2 * lam * (c ⬝ᵥ h) + h ⬝ᵥ C *ᵥ h) • h) - (h ⬝ᵥ C *ᵥ h) • c := by
    have hcc : c ⬝ᵥ C *ᵥ c = lam := by rw [hc.mulVec_eq, dotProduct_smul, hc.unit, smul_eq_mul,
      mul_one]
    have hhc : h ⬝ᵥ C *ᵥ c = lam * (c ⬝ᵥ h) := by
      rw [hc.mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hch : c ⬝ᵥ C *ᵥ h = lam * (c ⬝ᵥ h) := by rw [dotProduct_mulVec_comm hC, hhc]
    rw [ojaField_eq_zero hc, sub_zero, LinearMap.coe_toContinuousLinearMap', toLin'_apply,
      ojaJacobian_mulVec]
    simp only [ojaField, mulVec_add, add_dotProduct, dotProduct_add, hcc, hhc, hch]
    rw [hc.mulVec_eq]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  simp only [hrem]
  -- The first part: a scalar tending to `0` times `h`.
  have hφ : Tendsto (fun h : Fin n → ℝ => 2 * lam * (c ⬝ᵥ h) + h ⬝ᵥ C *ᵥ h) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun h : Fin n → ℝ => 2 * lam * (c ⬝ᵥ h) + h ⬝ᵥ C *ᵥ h :=
      (continuous_const.mul (continuous_const.dotProduct continuous_id)).add
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
    simpa using hcont.tendsto 0
  have h1 : (fun h : Fin n → ℝ => (2 * lam * (c ⬝ᵥ h) + h ⬝ᵥ C *ᵥ h) • h) =o[𝓝 0]
      fun h => h := by
    simpa using ((isLittleO_one_iff ℝ).mpr hφ).smul_isBigO (isBigO_refl (fun h => h) (𝓝 0))
  -- The second part: a quadratic form times `c`.
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (mulVecLin C)
  have hquad (h : Fin n → ℝ) : ‖(h ⬝ᵥ C *ᵥ h) • c‖ ≤ (n * ‖L‖ * ‖c‖) * ‖h‖ ^ 2 := by
    have hdot : |h ⬝ᵥ C *ᵥ h| ≤ n * (‖h‖ * ‖C *ᵥ h‖) := by
      calc |h ⬝ᵥ C *ᵥ h| ≤ ∑ i, |h i * (C *ᵥ h) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ‖h‖ * ‖C *ᵥ h‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm h i) (norm_le_pi_norm (C *ᵥ h) i) (abs_nonneg _)
              (norm_nonneg _)
        _ = n * (‖h‖ * ‖C *ᵥ h‖) := by simp
    have hL : ‖C *ᵥ h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
    rw [norm_smul, Real.norm_eq_abs]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc |h ⬝ᵥ C *ᵥ h| * ‖c‖ ≤ (n * (‖h‖ * (‖L‖ * ‖h‖))) * ‖c‖ := by
          gcongr
          exact hdot.trans (by gcongr)
      _ = (n * ‖L‖ * ‖c‖) * ‖h‖ ^ 2 := by ring
  have h2 : (fun h : Fin n → ℝ => (h ⬝ᵥ C *ᵥ h) • c) =o[𝓝 0] fun h => h :=
    (IsBigO.of_bound (n * ‖L‖ * ‖c‖) (Eventually.of_forall fun h => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] using hquad h)).trans_isLittleO
      (isLittleO_norm_pow_id one_lt_two)
  exact h1.neg_left.sub h2

-- For positive semidefinite `C` with a top unit eigenvector `c` for `λ₁`:
-- `x ⬝ᵥ C *ᵥ x ≤ λ₁ (x ⬝ᵥ x)`, with equality only if `C x = λ₁ x`.
private theorem dotProduct_mulVec_le {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) (x : Fin n → ℝ) :
    x ⬝ᵥ C *ᵥ x ≤ lam * (x ⬝ᵥ x) ∧ (x ⬝ᵥ C *ᵥ x = lam * (x ⬝ᵥ x) → C *ᵥ x = lam • x) := by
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
  -- In the eigenbasis, `y = Uᵀ x`.
  set y : Fin n → ℝ := Uᵀ *ᵥ x with hy
  have hquad : x ⬝ᵥ C *ᵥ x = ∑ i, mu i * y i ^ 2 := by
    rw [← hdot x (C *ᵥ x), mulVec_mulVec, hUC, ← mulVec_mulVec]
    simp only [dotProduct, mulVec_diagonal, ← hy]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : x ⬝ᵥ x = ∑ i, y i ^ 2 := by
    rw [← hdot x x, ← hy]
    simp only [dotProduct, sq]
  have hterm (i : Fin n) : 0 ≤ (lam - mu i) * y i ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hle i)) (sq_nonneg _)
  have hgap : lam * (x ⬝ᵥ x) - x ⬝ᵥ C *ᵥ x = ∑ i, (lam - mu i) * y i ^ 2 := by
    rw [hquad, hnorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i], fun heq => ?_⟩
  have hzero : ∀ i, (lam - mu i) * y i ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp (by linarith) i (Finset.mem_univ i)
  have hdy : diagonal mu *ᵥ y = lam • y := by
    funext i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hzero i) with h | h
    · rw [show mu i = lam by linarith]
    · rw [pow_eq_zero_iff two_ne_zero |>.mp h, mul_zero, mul_zero]
  have hxU : x = U *ᵥ y := by rw [hy, mulVec_mulVec, hU', one_mulVec]
  rw [hxU, mulVec_mulVec, hCU, ← mulVec_mulVec, hdy, mulVec_smul]

-- For positive semidefinite `C` and a top unit eigenvector `c` for `λ₁`, the quadratic form of
-- `J = C - λ₁ I - 2 λ₁ c cᵀ` is negative at every nonzero vector.
private theorem dotProduct_ojaJacobian_mulVec_neg {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c)
    (x : Fin n → ℝ) (hx : x ≠ 0) : x ⬝ᵥ ojaJacobian C lam c *ᵥ x < 0 := by
  have hJ : x ⬝ᵥ ojaJacobian C lam c *ᵥ x =
      x ⬝ᵥ C *ᵥ x - lam * (x ⬝ᵥ x) - 2 * lam * (c ⬝ᵥ x) ^ 2 := by
    rw [ojaJacobian_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm x c]
    ring
  obtain ⟨hle, heq⟩ := dotProduct_mulVec_le hC hc x
  rw [hJ]
  by_contra hnonneg
  push Not at hnonneg
  have hlam := hc.pos
  have hcx : c ⬝ᵥ x = 0 := by
    have : 2 * lam * (c ⬝ᵥ x) ^ 2 ≤ 0 := by linarith
    have hsq : (c ⬝ᵥ x) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
  have hCx : C *ᵥ x = lam • x := heq (by nlinarith [sq_nonneg (c ⬝ᵥ x)])
  obtain ⟨a, ha⟩ := hc.simple x hCx
  have ha0 : a = 0 := by
    have := hcx
    rw [ha, dotProduct_smul, hc.unit, smul_eq_mul, mul_one] at this
    exact this
  exact hx (by rw [ha, ha0, zero_smul])

-- For positive semidefinite `C` and a top unit eigenvector `c`, solutions of the Oja ODE that
-- start close enough to `c` approach it exponentially.
private theorem decay_near {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) :
    ∃ δ K κ : ℝ, 0 < δ ∧ 0 < K ∧ 0 < κ ∧ ∀ z : ℝ → Fin n → ℝ, IsOjaSolution C z →
      ‖z 0 - c‖ < δ → ∀ t, 0 ≤ t → ‖z t - c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 - c‖ := by
  obtain ⟨δ, K, κ, hδ, hK, hκ, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      (ojaField_eq_zero hc) (hasFDerivAt_ojaField hC hc)
      (Matrix.isHurwitz_of_dotProduct_mulVec_neg (dotProduct_ojaJacobian_mulVec_neg hC hc))
  refine ⟨δ, K, κ, hδ, hK, hκ, fun z hz hz0 t ht => ?_⟩
  simpa only [neg_mul] using hdec z hz hz0 t ht

/-- **Exponential stability of the principal eigenvector** (Oja 1982). Under the hypotheses of
`tendsto_oja`, there are `δ > 0`, `K > 0` and `κ > 0` such that every solution `z` of the
averaged Oja ODE on `[0, ∞)` with `‖z(0) - c‖ < δ` satisfies
`‖z(t) - c‖ ≤ K e^{-κ t} ‖z(0) - c‖` for all `t ≥ 0`, and likewise every solution with
`‖z(0) + c‖ < δ` satisfies `‖z(t) + c‖ ≤ K e^{-κ t} ‖z(0) + c‖` for all `t ≥ 0`.

Source: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol.
15 (1982) 267–273. -/
public theorem exponentially_stable_oja {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) :
    ∃ δ > 0, ∃ K > 0, ∃ κ > 0, ∀ z : ℝ → Fin n → ℝ, IsOjaSolution C z →
      (‖z 0 - c‖ < δ → ∀ t, 0 ≤ t → ‖z t - c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 - c‖) ∧
      (‖z 0 + c‖ < δ → ∀ t, 0 ≤ t → ‖z t + c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 + c‖) := by
  obtain ⟨δ₁, K₁, κ₁, hδ₁, hK₁, hκ₁, h₁⟩ := decay_near hC hc
  obtain ⟨δ₂, K₂, κ₂, hδ₂, hK₂, hκ₂, h₂⟩ := decay_near hC (isTopEigenvector_neg hc)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, lt_max_of_lt_left hK₁, min κ₁ κ₂,
    lt_min hκ₁ hκ₂, fun z hz => ⟨fun hz0 t ht => ?_, fun hz0 t ht => ?_⟩⟩
  · have h := h₁ z hz (lt_of_lt_of_le hz0 (min_le_left _ _)) t ht
    have hexp : Real.exp (-κ₁ * t) ≤ Real.exp (-min κ₁ κ₂ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left κ₁ κ₂])
    calc ‖z t - c‖ ≤ K₁ * Real.exp (-κ₁ * t) * ‖z 0 - c‖ := h
      _ ≤ max K₁ K₂ * Real.exp (-min κ₁ κ₂ * t) * ‖z 0 - c‖ := by
        gcongr
        exact le_max_left _ _
  · have hneg : ∀ s, z s - -c = z s + c := fun s => sub_neg_eq_add _ _
    have h := h₂ z hz (by rw [hneg]; exact lt_of_lt_of_le hz0 (min_le_right _ _)) t ht
    rw [hneg, hneg] at h
    have hexp : Real.exp (-κ₂ * t) ≤ Real.exp (-min κ₁ κ₂ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right κ₁ κ₂])
    calc ‖z t + c‖ ≤ K₂ * Real.exp (-κ₂ * t) * ‖z 0 + c‖ := h
      _ ≤ max K₁ K₂ * Real.exp (-min κ₁ κ₂ * t) * ‖z 0 + c‖ := by
        gcongr
        exact le_max_right _ _

end Domains.Biology.Neuroscience.OjaRuleExponentiallyStableOja
