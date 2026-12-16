/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The MINDy neural mass model and its transfer function

The continuous equation describes an instantaneous derivative. The discrete fitting equation
prescribes a finite increment; neither is assumed to imply the other. The two equations use
the same vector field and additive noise. The paper describes the noise as uncorrelated across
regions; the theorem assumes independence at each time. Neither the noise law nor positivity
of the decay rates is needed for the deterministic identities.

## References

* [M. F. Singh, T. S. Braver, M. W. Cole and S. Ching, *Estimation and validation of
  individualized dynamic brain models with resting state fMRI*
  (§§2.1–2.2, Eqs. (1)–(3))][singh2020mindy]
  gives the model and its transfer function. The slope formula, saturation limits and
  linearization at the origin are derived here from those equations.
-/

namespace WantedExt.Biology.MINDyNeuralMassWanted

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff Matrix

@[expose] public section

/-- The MINDy transfer function ψ_α(x) = sqrt(α² + (bx + 1/2)²) − sqrt(α² + (bx − 1/2)²), for
real curvature α, hyperparameter b and input x. -/
noncomputable def transfer (α b x : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 + (b * x + 1 / 2) ^ 2) -
    Real.sqrt (α ^ 2 + (b * x - 1 / 2) ^ 2)

/-- The noise-free MINDy vector field F(x) = W ψ(x) − D x, where W is the connectivity matrix, ψ
applies the transfer with curvature α_i and hyperparameter b to the i-th coordinate and D is the
diagonal matrix of the decay rates D_i. -/
noncomputable def field {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  W *ᵥ (fun i => transfer (α i) b (x i)) - Matrix.diagonal D *ᵥ x

/-- The trajectory x is differentiable at time t with x′(t) = F(x(t)) + ε(t), where F is the
noise-free MINDy vector field with connectivity matrix W, decay rates D, curvatures α and
hyperparameter b, and ε is the noise. -/
def IsContinuousModelAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b : ℝ) (ε x : ℝ → Fin N → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x (field W D α b (x t) + ε t) t

/-- x(t + Δt) − x(t) = Δt (F(x(t)) + ε(t)), where F is the noise-free MINDy vector field with
connectivity matrix W, decay rates D, curvatures α and hyperparameter b, and ε is the noise. -/
def IsDiscreteFitAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b Δt : ℝ) (ε x : ℝ → Fin N → ℝ) (t : ℝ) : Prop :=
  x (t + Δt) - x t = Δt • (field W D α b (x t) + ε t)

end

-- The derivative of the smoothed absolute value at either shifted input.
private theorem hasDerivAt_root {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.sqrt (a ^ 2 + v ^ 2))
      (u / Real.sqrt (a ^ 2 + u ^ 2)) u := by
  have h := ((hasDerivAt_pow 2 u).const_add (a ^ 2)).sqrt (by dsimp; positivity)
  convert h using 1
  norm_num
  ring

private theorem strictMono_rootSlope {a : ℝ} (ha : 0 < a) :
    StrictMono (fun u : ℝ => u / Real.sqrt (a ^ 2 + u ^ 2)) := by
  apply strictMono_of_deriv_pos
  intro u
  have hr : 0 < Real.sqrt (a ^ 2 + u ^ 2) := by positivity
  rw [((hasDerivAt_id' u).fun_div (hasDerivAt_root ha u) hr.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hr)
  change 0 < 1 * Real.sqrt _ - u * (u / Real.sqrt _)
  rw [one_mul, sub_pos, ← mul_div_assoc, div_lt_iff₀ hr, ← sq]
  rw [Real.mul_self_sqrt (by positivity)]
  exact lt_add_of_pos_left _ (sq_pos_of_pos ha)

private theorem hasDerivAt_transfer {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    HasDerivAt (transfer a b)
      (((b * x + 1 / 2) / Real.sqrt (a ^ 2 + (b * x + 1 / 2) ^ 2) -
        (b * x - 1 / 2) / Real.sqrt (a ^ 2 + (b * x - 1 / 2) ^ 2)) * b) x := by
  have hbx : HasDerivAt (fun y : ℝ => b * y) b x := hasDerivAt_const_mul b
  exact (((hasDerivAt_root ha _).comp x (hbx.add_const (1 / 2))).sub
    ((hasDerivAt_root ha _).comp x (hbx.sub_const (1 / 2)))).congr_deriv (sub_mul ..).symm

private theorem hasDerivAt_transfer_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (transfer a b) (b / Real.sqrt (a ^ 2 + 1 / 4)) 0 := by
  apply (hasDerivAt_transfer ha b 0).congr_deriv
  norm_num
  ring

private theorem odd_transfer (a b : ℝ) : Function.Odd (transfer a b) := by
  intro x
  have hp : b * -x + 1 / 2 = -(b * x - 1 / 2) := by ring
  have hm : b * -x - 1 / 2 = -(b * x + 1 / 2) := by ring
  simp only [transfer, hp, hm, neg_sq]
  exact (neg_sub ..).symm

private theorem contDiff_transfer {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ ∞ (transfer a b) := by
  unfold transfer
  apply ContDiff.sub <;> apply ContDiff.sqrt <;> first | fun_prop | intro x; dsimp; positivity

-- Rationalizing the difference isolates an error that vanishes at positive infinity.
private theorem tendsto_root_sub (a : ℝ) :
    Tendsto (fun u : ℝ => Real.sqrt (a ^ 2 + u ^ 2) - u) atTop (𝓝 0) := by
  have hden : Tendsto (fun u : ℝ => Real.sqrt (a ^ 2 + u ^ 2) + u) atTop atTop :=
    tendsto_atTop_mono (fun u => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  apply (hden.const_div_atTop (a ^ 2)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  apply (div_eq_iff (by positivity)).2
  nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + u ^ 2 by positivity)]

private theorem tendsto_transfer_atTop (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (transfer a b) atTop (𝓝 1) := by
  have shift (c : ℝ) : Tendsto (fun x : ℝ => b * x + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop hb)
  have hp := (tendsto_root_sub a).comp (shift (1 / 2))
  have hm := (tendsto_root_sub a).comp (shift (-(1 / 2)))
  have h := (hp.sub hm).add_const 1
  rw [sub_zero, zero_add] at h
  apply h.congr
  intro x
  simp only [Function.comp_apply, ← sub_eq_add_neg, transfer]
  ring

-- Linearize the coordinatewise transfer first; the two remaining maps are linear.
private theorem hasFDerivAt_field_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b : ℝ) (hα : ∀ i, 0 < α i) :
    HasFDerivAt (field W D α b)
      (Matrix.toLin' (W * Matrix.diagonal (fun i => b / Real.sqrt (α i ^ 2 + 1 / 4)) -
        Matrix.diagonal D)).toContinuousLinearMap 0 := by
  let gain (i : Fin N) := b / Real.sqrt (α i ^ 2 + 1 / 4)
  let L (M : Matrix (Fin N) (Fin N) ℝ) := (Matrix.toLin' M).toContinuousLinearMap
  have hdiag : HasFDerivAt (fun (x : Fin N → ℝ) i => transfer (α i) b (x i))
      (L (Matrix.diagonal gain)) 0 := by
    apply hasFDerivAt_pi'.2
    intro i
    apply ((hasDerivAt_transfer_zero (hα i) b).comp_hasFDerivAt
      (f := fun x : Fin N → ℝ => x i) 0 (hasFDerivAt_apply i 0)).congr_fderiv
    ext v
    exact (Matrix.mulVec_diagonal gain v i).symm
  apply (((L W).hasFDerivAt.comp 0 hdiag).sub (L (Matrix.diagonal D)).hasFDerivAt).congr_fderiv
  ext v i
  change (W *ᵥ (Matrix.diagonal gain *ᵥ v)) i - (Matrix.diagonal D *ᵥ v) i =
    ((W * Matrix.diagonal gain - Matrix.diagonal D) *ᵥ v) i
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]

-- These conclusions use the noise only through its value at the chosen outcome and time.
private theorem mindy_model_and_transfer_pointwise {N : ℕ} {Ω : Type*}
    (W : Matrix (Fin N) (Fin N) ℝ) (D α : Fin N → ℝ) (b : ℝ)
    (hα : ∀ i, 0 < α i) (hb : 0 < b) (ε : ℝ → Ω → Fin N → ℝ) :
    (∀ (outcome : Ω) (x : ℝ → Fin N → ℝ) (t : ℝ),
      IsContinuousModelAt W D α b (fun s => ε s outcome) x t ↔
        HasDerivAt x
          (W *ᵥ (fun i => transfer (α i) b (x t i)) -
            Matrix.diagonal D *ᵥ x t + ε t outcome) t) ∧
    (∀ (outcome : Ω) (x : ℝ → Fin N → ℝ) (t Δt : ℝ),
      IsDiscreteFitAt W D α b Δt (fun s => ε s outcome) x t ↔
        x (t + Δt) - x t =
          Δt • (W *ᵥ (fun i => transfer (α i) b (x t i)) -
            Matrix.diagonal D *ᵥ x t + ε t outcome)) ∧
    (∀ a : ℝ, 0 < a →
      Function.Odd (transfer a b) ∧ ContDiff ℝ ∞ (transfer a b) ∧
      StrictMono (transfer a b) ∧
      Tendsto (transfer a b) atTop (𝓝 1) ∧
      Tendsto (transfer a b) atBot (𝓝 (-1)) ∧
      HasDerivAt (transfer a b) (b / Real.sqrt (a ^ 2 + 1 / 4)) 0) ∧
    (∀ a₁ a₂ : ℝ, 0 < a₁ → 0 < a₂ → a₁ < a₂ →
      deriv (transfer a₂ b) 0 < deriv (transfer a₁ b) 0) ∧
    field W D α b 0 = 0 ∧
    HasFDerivAt (field W D α b)
      (Matrix.toLin' (W * Matrix.diagonal (fun i => b / Real.sqrt (α i ^ 2 + 1 / 4)) -
        Matrix.diagonal D)).toContinuousLinearMap 0 := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_, ?_, ?_,
    hasFDerivAt_field_zero W D α b hα⟩
  · intro a ha
    have hodd := odd_transfer a b
    have htop := tendsto_transfer_atTop a hb
    refine ⟨hodd, contDiff_transfer ha b, ?_, htop, ?_, hasDerivAt_transfer_zero ha b⟩
    · apply strictMono_of_deriv_pos
      intro x
      rw [(hasDerivAt_transfer ha b x).deriv]
      exact mul_pos (sub_pos.mpr (strictMono_rootSlope ha (show b * x - 1 / 2 < b * x + 1 / 2 by
        linarith))) hb
    · simpa only [Function.comp_def, hodd _, neg_neg] using (htop.comp tendsto_neg_atBot_atTop).neg
  · intro a₁ a₂ h₁ h₂ hlt
    rw [(hasDerivAt_transfer_zero h₂ b).deriv, (hasDerivAt_transfer_zero h₁ b).deriv]
    apply div_lt_div_of_pos_left hb (by positivity)
    apply Real.sqrt_lt_sqrt (by positivity)
    exact add_lt_add_left (pow_lt_pow_left₀ hlt h₁.le (by decide : 2 ≠ 0)) _
  · have hz : (fun i => transfer (α i) b 0) = 0 :=
      funext fun i => (odd_transfer (α i) b).map_zero
    simp [field, hz]

-- Probability normalization, positive decay, measurability and independence belong to the
-- source model. The pointwise conclusions hold without these four hypotheses.
/-- For finitely many brain regions, MINDy uses positive regional decay rates and curvatures,
a positive global hyperparameter, and process noise independent across regions at each time.
The continuous-time dynamics and the discrete-time fitting constraint are stated as separate
predicates at a specified time, with an explicit sampling interval. Noise coordinates are
measurable random variables on a probability space; no independence between times is assumed.

For every positive scalar curvature the transfer is odd, smooth, strictly increasing, and
saturates at `±1`. Its derivative at zero is `b / sqrt (α² + 1/4)`; smaller positive curvature
increases that slope. Zero is an equilibrium of the noise-free field, whose derivative there
has matrix `W * diag (b / sqrt (αᵢ² + 1/4)) - diag D`.

Source: M. F. Singh, T. S. Braver, M. W. Cole and S. Ching, "Estimation and validation of
individualized dynamic brain models with resting state fMRI", Neuroimage (2020),
Sections 2.1–2.2, Eqs. (1)–(3), https://doi.org/10.1016/j.neuroimage.2020.117046. -/
public theorem mindy_model_and_transfer {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P] (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b : ℝ) (_hD : ∀ i, 0 < D i) (hα : ∀ i, 0 < α i)
    (hb : 0 < b) (ε : ℝ → Ω → Fin N → ℝ)
    (_hεmeas : ∀ t i, Measurable (fun outcome => ε t outcome i))
    (_hεindep : ∀ t, iIndepFun (fun i outcome => ε t outcome i) P) :
    (∀ (outcome : Ω) (x : ℝ → Fin N → ℝ) (t : ℝ),
      IsContinuousModelAt W D α b (fun s => ε s outcome) x t ↔
        HasDerivAt x
          (W *ᵥ (fun i => transfer (α i) b (x t i)) -
            Matrix.diagonal D *ᵥ x t + ε t outcome) t) ∧
    (∀ (outcome : Ω) (x : ℝ → Fin N → ℝ) (t Δt : ℝ),
      IsDiscreteFitAt W D α b Δt (fun s => ε s outcome) x t ↔
        x (t + Δt) - x t =
          Δt • (W *ᵥ (fun i => transfer (α i) b (x t i)) -
            Matrix.diagonal D *ᵥ x t + ε t outcome)) ∧
    (∀ a : ℝ, 0 < a →
      Function.Odd (transfer a b) ∧ ContDiff ℝ ∞ (transfer a b) ∧
      StrictMono (transfer a b) ∧
      Tendsto (transfer a b) atTop (𝓝 1) ∧
      Tendsto (transfer a b) atBot (𝓝 (-1)) ∧
      HasDerivAt (transfer a b) (b / Real.sqrt (a ^ 2 + 1 / 4)) 0) ∧
    (∀ a₁ a₂ : ℝ, 0 < a₁ → 0 < a₂ → a₁ < a₂ →
      deriv (transfer a₂ b) 0 < deriv (transfer a₁ b) 0) ∧
    field W D α b 0 = 0 ∧
    HasFDerivAt (field W D α b)
      (Matrix.toLin' (W * Matrix.diagonal (fun i => b / Real.sqrt (α i ^ 2 + 1 / 4)) -
        Matrix.diagonal D)).toContinuousLinearMap 0 :=
  mindy_model_and_transfer_pointwise W D α b hα hb ε

end WantedExt.Biology.MINDyNeuralMassWanted
