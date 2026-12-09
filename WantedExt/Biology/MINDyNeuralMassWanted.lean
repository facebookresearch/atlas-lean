/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Independence.Basic

/-! # The MINDy neural mass model and its transfer function -/

@[expose] public section

namespace WantedExt.Biology.MINDyNeuralMassWanted

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff Matrix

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
public theorem_wanted mindy_model_and_transfer {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Matrix (Fin N) (Fin N) ℝ)
    (D α : Fin N → ℝ) (b : ℝ) (hD : ∀ i, 0 < D i) (hα : ∀ i, 0 < α i)
    (hb : 0 < b) (ε : ℝ → Ω → Fin N → ℝ)
    (hεmeas : ∀ t i, Measurable (fun outcome => ε t outcome i))
    (hεindep : ∀ t, iIndepFun (fun i outcome => ε t outcome i) P) :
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
        Matrix.diagonal D)).toContinuousLinearMap 0

end WantedExt.Biology.MINDyNeuralMassWanted
