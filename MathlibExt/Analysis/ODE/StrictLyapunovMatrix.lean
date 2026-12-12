/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# A prescribed exponential rate from a strict Lyapunov matrix inequality

The strict margin on the unit sphere absorbs the nonlinear remainder of a field differentiable
at an equilibrium. A quadratic sublevel traps nearby forward solutions. Neither linear decay
alone nor an assumption that the trajectory stays in the linearization neighborhood is used.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology

namespace MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def form (P : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp P.toBilin')

private theorem form_apply (P : Matrix ι ι ℝ) (v w : ι → ℝ) :
    form P v w = v ⬝ᵥ (P *ᵥ w) := P.toBilin'_apply' v w

private theorem quadratic_lower {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ v : ι → ℝ, c * ‖v‖ ^ 2 ≤ form P v v := by
  let B := form P
  have hd (x : ι → ℝ) := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hc : Continuous (fun v => B v v) := continuous_iff_continuousAt.2 fun x =>
    (hd x).continuousAt
  obtain ⟨c, hc₀, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_forall_le' hc.continuousOn
    (a := (0 : ℝ)) fun v hv => by
      have hn : v ≠ 0 := by rintro rfl; simp at hv
      simpa [B, form_apply] using hP.dotProduct_mulVec_pos hn
  refine ⟨c, hc₀, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let w := NormedSpace.normalize v
  have hw : w ∈ sphere 0 1 := by simpa [w, mem_sphere] using NormedSpace.norm_normalize hv
  calc c * ‖v‖ ^ 2 ≤ B w w * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hmin w hw) (sq_nonneg _)
    _ = B (‖v‖ • w) (‖v‖ • w) := by simp [smul_eq_mul]; ring
    _ = form P v v := by simp [w, B]

private theorem local_dissipation {f : (ι → ℝ) → ι → ℝ} {z : ι → ℝ} {A P : Matrix ι ι ℝ}
    {ρ : ℝ} (hz : f z = 0) (hd : HasFDerivAt f (LinearMap.toContinuousLinearMap A.toLin') z)
    (hQ : (-(Aᵀ * P + P * A + (2 * ρ) • P)).PosDef) :
    ∃ R > 0, ∀ x, ‖x - z‖ < R →
      form P (x - z) (f x) + form P (f x) (x - z) ≤ -(2 * ρ) * form P (x - z) (x - z) := by
  let B := form P
  obtain ⟨c, hc, hmargin⟩ := quadratic_lower hQ
  let K := ‖B‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hBK : ‖B‖ ≤ K := by dsimp [K]; linarith
  let ε := c / (2 * K)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R, hR, hrem⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε)
  refine ⟨R, hR, fun x hx => ?_⟩
  let v := x - z
  let e := f x - A *ᵥ v
  have he : ‖e‖ ≤ ε * ‖v‖ := by
    have h := hrem v (by simpa [v] using hx)
    simpa [e, v, hz, Matrix.toLin'_apply, add_sub_cancel, add_sub_cancel_left] using h
  have hlin := hmargin v
  simp only [form_apply, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hlin
  have htrans : v ⬝ᵥ Aᵀ *ᵥ (P *ᵥ v) = (A *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec v Aᵀ, Matrix.vecMul_transpose]
  rw [htrans] at hlin
  have bound (p q : ι → ℝ) : B p q ≤ K * ‖p‖ * ‖q‖ :=
    (le_abs_self _).trans <| (B.le_opNorm₂ p q).trans (by gcongr)
  have hb₁ := bound v e
  have hb₂ := bound e v
  have hsum : B v e + B e v ≤ c * ‖v‖ ^ 2 := by
    calc B v e + B e v ≤ 2 * K * ‖v‖ * ‖e‖ := by linarith only [hb₁, hb₂]
      _ ≤ 2 * K * ‖v‖ * (ε * ‖v‖) := by gcongr
      _ = c * ‖v‖ ^ 2 := by dsimp [ε]; field_simp
  change B v (f x) + B (f x) v ≤ -(2 * ρ) * B v v
  rw [show f x = A *ᵥ v + e by dsimp [e]; abel]
  simp only [map_add, add_apply]
  simp only [B, form_apply] at hsum ⊢
  linarith

/-- **Local exponential rate from a strict quadratic certificate.** Suppose a real vector field
`f` on a finite coordinate space vanishes at `z` and is Fréchet differentiable there with
Jacobian `A`. If `ρ > 0`, `P` is positive definite, and `AᵀP + PA + 2ρP` is negative definite,
there are `δ,C > 0` such that every forward solution starting within sup-norm distance `δ` of `z`
satisfies `‖x(t) - z‖ ≤ C exp(-ρt) ‖x(0) - z‖` for all `t ≥ 0`. This estimates forward solutions;
it does not assert existence for a field differentiable only at a single point.

Sources: Ponsiglione et al., *Bioengineering* 10 (2023), 835, §2.6, (35), (39)–(46),
https://doi.org/10.3390/bioengineering10070835. The nonlinear remainder and trapping argument
for a single fixed field are derived here. -/
theorem decay_of_strict_lyapunov_matrix {f : (ι → ℝ) → ι → ℝ} {z : ι → ℝ}
    {A P : Matrix ι ι ℝ} {ρ : ℝ} (hz : f z = 0)
    (hd : HasFDerivAt f (LinearMap.toContinuousLinearMap A.toLin') z) (hρ : 0 < ρ)
    (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A + (2 * ρ) • P)).PosDef) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ → ι → ℝ, IsForwardSolution f x → ‖x 0 - z‖ < δ →
      ∀ t ≥ 0, ‖x t - z‖ ≤ C * Real.exp (-(ρ * t)) * ‖x 0 - z‖ := by
  let B := form P
  let V := fun x : ι → ℝ => B (x - z) (x - z)
  let D := fun x : ι → ℝ => B (x - z) + B.flip (x - z)
  have hV (x : ι → ℝ) : HasFDerivAt V (D x) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
    exact (B.hasFDerivAt_of_bilinear h h).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨c, hc, hl⟩ := quadratic_lower hP
  obtain ⟨R, hR, hdiss⟩ := local_dissipation hz hd hQ
  let m := c * R ^ 2 / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hVz : V z = 0 := by simp [V]
  obtain ⟨δ, hδ, hinit⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hV z).continuousAt.eventually (gt_mem_nhds (hVz ▸ hm : V z < m)))
  have hin (a : ι → ℝ) (ha : V a ≤ m) : ‖a - z‖ < R := by
    have h := hl (a - z)
    change c * ‖a - z‖ ^ 2 ≤ V a at h
    by_contra! hbad
    have hsq := mul_self_le_mul_self hR.le hbad
    dsimp [m] at ha
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le, mul_pos hc (sq_pos_of_pos hR)]
  let K := ‖B‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ, hδ, Real.sqrt (K / c), Real.sqrt_pos.2 (div_pos hK hc), fun x hx hx₀ => ?_⟩
  have hstart : V (x 0) ≤ m := (hinit (x 0) (by simpa [mem_ball, dist_eq_norm] using hx₀)).le
  have hpath (t : ℝ) (ht : 0 ≤ t) := (hV (x t)).comp_hasDerivAt t (hx t ht)
  have hstay (t : ℝ) (ht : 0 ≤ t) : V (x t) ≤ m := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := V ∘ x) (B := fun _ => m)
      (fun s hs => (hpath s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hpath s hs.1).hasDerivWithinAt) hstart (fun s => hasDerivAt_const s m)
      ?_ (right_mem_Icc.mpr ht)
    intro s _ heq
    change V (x s) = m at heq
    have h := hdiss (x s) (hin _ heq.le)
    change D (x s) (f (x s)) ≤ -(2 * ρ) * V (x s) at h
    rw [heq] at h
    exact h.trans_lt (by nlinarith [mul_pos hρ hm])
  intro t ht
  have hsol : IsIntegralCurveOn x (fun _ => f) (Ici 0) := fun s hs => (hx s hs).hasDerivWithinAt
  have h := hsol.norm_sub_le_of_lyapunov (s := ball z R)
    (fun s hs => by simpa [mem_ball, dist_eq_norm] using hin _ (hstay s hs))
    (fun a _ => hV a) (a := 2 * ρ)
    (fun _ _ a ha => hdiss a (by simpa [mem_ball, dist_eq_norm] using ha)) hc
    (fun a _ => hl (a - z)) (c₂ := K) (fun a _ => by
      calc V a ≤ ‖B‖ * ‖a - z‖ * ‖a - z‖ := (le_abs_self _).trans (B.le_opNorm₂ _ _)
        _ ≤ K * ‖a - z‖ ^ 2 := by dsimp [K]; nlinarith [sq_nonneg ‖a - z‖]) ht
  simpa only [show 2 * ρ / 2 = ρ by ring, neg_mul] using h

end MathlibExt.Analysis.ODE
