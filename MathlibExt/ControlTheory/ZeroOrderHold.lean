/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.Duhamel
import MathlibExt.ControlTheory.StateSpace.Coefficients

/-!
# Zero-order-hold sampling

A continuous matrix-system trajectory over the reals or complexes that solves the ODE with
constant input on each closed sampling interval (using within-interval derivatives) has an
exact discrete recurrence. For positive real sample period, the same proposition records both
integral forms of the sampled input coefficient, the matrix identity for the integral, and
the simplifications for zero and invertible state matrices.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, §2.10, Definition 2.10.1 (p. 72),
  and §3.4, equation (3.10) and the following matrix identity (pp. 99–100).
  <https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace ControlTheory

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]

-- The real-linear realization of a square matrix on its coordinate space.
private noncomputable def realMatrixAction : Matrix n n 𝕜 →L[ℝ] (n → 𝕜) →L[ℝ] (n → 𝕜) :=
  let f : Matrix n n 𝕜 →ₗ[𝕜] ((n → 𝕜) →L[𝕜] (n → 𝕜)) :=
    (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (n → 𝕜)).toLinearMap.comp
      (Matrix.toLinAlgEquiv' : Matrix n n 𝕜 ≃ₐ[𝕜] Module.End 𝕜 (n → 𝕜)).toLinearMap
  ((ContinuousLinearMap.restrictScalarsₗ 𝕜 (n → 𝕜) (n → 𝕜) ℝ ℝ).comp
    (f.restrictScalars ℝ)).toContinuousLinearMap

private theorem realMatrixAction_apply (M : Matrix n n 𝕜) (v : n → 𝕜) :
    (realMatrixAction (𝕜 := 𝕜) (n := n)) M v = M *ᵥ v := rfl

-- Restricting an endomorphism to real scalars preserves the exponential.
private theorem exp_restrictScalars {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (T : E →L[𝕜] E) :
    NormedSpace.exp (T.restrictScalars ℝ) = (NormedSpace.exp T).restrictScalars ℝ := by
  let φ : (E →L[𝕜] E) →+* (E →L[ℝ] E) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let := NormedAlgebra.restrictScalars ℚ 𝕜 (E →L[𝕜] E)
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hφ : Continuous φ :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜 E E ℝ ℝ).continuous
  exact (NormedSpace.map_exp (𝔸 := E →L[𝕜] E) (𝔹 := E →L[ℝ] E) φ hφ T).symm

private theorem exp_realMatrixAction_apply (A : Matrix n n 𝕜) (s : ℝ) (v : n → 𝕜) :
    (NormedSpace.exp (s • (realMatrixAction (𝕜 := 𝕜) (n := n)) A)) v =
      NormedSpace.exp (s • A) *ᵥ v := by
  let T : (n → 𝕜) →L[𝕜] (n → 𝕜) := LinearMap.toContinuousLinearMap A.toLin'
  change (NormedSpace.exp (s • T.restrictScalars ℝ)) v = _
  rw [← ContinuousLinearMap.restrictScalars_smul, exp_restrictScalars,
    ContinuousLinearMap.coe_restrictScalars']
  exact Matrix.exp_to_clm A s v

private theorem held_step (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (v : m → 𝕜)
    {x : ℝ → n → 𝕜} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn x (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ v) (Icc a b) t) :
    x b = NormedSpace.exp ((b - a) • A) *ᵥ x a +
      ((∫ s in 0..b - a, NormedSpace.exp (s • A)) * B) *ᵥ v := by
  let S := StateSpaceCoeffs.ofMatrix A B (0 : Matrix Unit n 𝕜) (0 : Matrix Unit m 𝕜)
  let L := S.A.restrictScalars ℝ
  let w := S.B v
  have hL₁ (z : n → 𝕜) : L z = A *ᵥ z := StateSpaceCoeffs.ofMatrix_A_apply (p := Unit) A B 0 0 z
  have hL₂ : L = (realMatrixAction (𝕜 := 𝕜) (n := n)) A := by
    ext z : 1
    rw [hL₁, realMatrixAction_apply]
  have hw : w = B *ᵥ v := StateSpaceCoeffs.ofMatrix_B_apply A B _ _ v
  -- Compare the given trajectory to the constant-forcing Duhamel solution on this interval only.
  obtain ⟨y, hy₀, hyform, hyderiv, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants L (fun _ => w) a (x a)
      continuous_const
  have hycont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hyderiv t).continuousAt
  have hxy : EqOn x y (Icc a b) := by
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ z => L z + w)
      (s := fun _ => univ) (K := ‖L‖₊)
    · intro t ht
      simpa only [add_zero] using (L.lipschitzWith.add (LipschitzWith.const w)).lipschitzOnWith
    · exact hcont
    · intro t ht
      have ht' : Icc a b ∈ 𝓝[Ici t] t := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
          with s hs hs'
        exact ⟨ht.1.trans hs, hs'.le⟩
      simpa only [hL₁, hw] using (hode t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ht'
    · exact fun _ _ => mem_univ _
    · exact hycont.continuousOn
    · exact fun t _ => (hyderiv t).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
    · exact hy₀.symm
  rw [hxy (right_mem_Icc.mpr hab), hyform b, hL₂]
  simp only [exp_realMatrixAction_apply]
  congr 1
  let M := (ContinuousLinearMap.apply ℝ (n → 𝕜) w).comp
    (realMatrixAction : Matrix n n 𝕜 →L[ℝ] (n → 𝕜) →L[ℝ] (n → 𝕜))
  have hM (Q : Matrix n n 𝕜) : M Q = Q *ᵥ w := realMatrixAction_apply Q w
  have hcontExp : Continuous (fun s : ℝ => NormedSpace.exp (s • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous
  calc
    (∫ s in a..b, NormedSpace.exp ((b - s) • A) *ᵥ w) =
        ∫ s in 0..b - a, M (NormedSpace.exp (s • A)) := by
      simp_rw [hM]
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_left (a := a) (b := b)
          (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ w) b)
    _ = M (∫ s in 0..b - a, NormedSpace.exp (s • A)) :=
      M.intervalIntegral_comp_comm (hcontExp.intervalIntegrable _ _)
    _ = _ := by rw [hM, hw, Matrix.mulVec_mulVec]

/-- **Zero-order-hold sampling of a linear time-invariant system.** Let $A$ and $B$ be
matrices over $\mathbb R$ or $\mathbb C$ with finite state and input index types, let
$\delta>0$ be a real sampling period, and let $(u_k)_{k\in\mathbb N}$ be an input sequence.
Suppose $x$ is continuous on $[0,\infty)$ and satisfies $x'(t)=Ax(t)+Bu_k$ on each
$[k\delta,(k+1)\delta]$, using derivatives within that interval. The derivatives at a shared
endpoint need not agree across a switch.

Write $F=e^{\delta A}$, $H=\int_0^\delta e^{sA}\,ds$, and $G=HB$. Then for every $k$,
$x((k+1)\delta)=Fx(k\delta)+Gu_k$. Also $H=\int_0^\delta e^{(\delta-s)A}\,ds$,
$AH=F-I$, $G=\delta B$ when $A=0$, and $G=A^{-1}(F-I)B$ when $A$ is invertible.
The theorem also allows empty state or input index types.

Source: Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed. (1998), §2.10, Definition 2.10.1 (p. 72), and §3.4, equation (3.10) and
its associated identities (pp. 99–100). -/
theorem zero_order_hold_sampling (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (δ : ℝ) (hδ : 0 < δ) (u : ℕ → m → 𝕜) (x : ℝ → n → 𝕜)
    (hx : ContinuousOn x (Ici 0))
    (hode : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (k * δ) ((k + 1) * δ) →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u k) (Icc (k * δ) ((k + 1) * δ)) t) :
    let F := NormedSpace.exp (δ • A)
    let H := ∫ s in 0..δ, NormedSpace.exp (s • A)
    let G := H * B
    (∀ k : ℕ, x ((k + 1) * δ) = F *ᵥ x (k * δ) + G *ᵥ u k) ∧
      H = (∫ s in 0..δ, NormedSpace.exp ((δ - s) • A)) ∧
      A * H = F - 1 ∧
      (A = 0 → G = δ • B) ∧
      (IsUnit A → G = A⁻¹ * (F - 1) * B) := by
  let F := NormedSpace.exp (δ • A)
  let H := ∫ s in 0..δ, NormedSpace.exp (s • A)
  have hAH : A * H = F - 1 := by
    have hcont : Continuous (fun s : ℝ => NormedSpace.exp (s • A)) :=
      (differentiable_exp_smul_const ℝ A).continuous
    let L := ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) A
    calc
      A * H = ∫ s in 0..δ, A * NormedSpace.exp (s • A) :=
        (L.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm
      _ = F - 1 := by
        rw [show F - 1 = NormedSpace.exp (δ • A) - NormedSpace.exp ((0 : ℝ) • A) by
          simp [F]]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_exp_smul_const' A s)
          ((continuous_const.mul hcont).intervalIntegrable _ _)
  refine ⟨?_, ?_, hAH, ?_, ?_⟩
  · intro k
    have hd : ((k + 1 : ℝ) * δ) - k * δ = δ := by ring
    have ha : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hab : (k : ℝ) * δ ≤ (k + 1) * δ := by linarith
    simpa only [hd] using held_step A B (u k) hab
      (hx.mono fun _ ht => ha.trans ht.1) (hode k)
  · exact (by simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := δ)
        (fun s : ℝ => NormedSpace.exp (s • A)) δ).symm)
  · intro hA
    simp [hA, intervalIntegral.integral_const]
  · intro hA
    change H * B = A⁻¹ * (F - 1) * B
    rw [← hAH, Matrix.nonsing_inv_mul_cancel_left A H ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

end ControlTheory
