/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup

/-! # Lyapunov-exponent bounds for subthreshold noisy LIF dynamics -/

@[expose] public section

namespace WantedExt.Biology.NoisyLIFLyapunovWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Matrix.Norms.Frobenius

/-- Membrane potentials with the Euclidean norm. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The subthreshold drift `f(u, I) = a₁ u + B₁ I`. -/
noncomputable def drift {d : ℕ} (a₁ : ℝ) (B₁ : Matrix (Fin d) (Fin d) ℝ)
    (u I : State d) : State d :=
  a₁ • u + WithLp.toLp 2 (B₁.mulVec (fun i => I i))

/-- The diagonal diffusion `g(u, I) = a₂ diag(1) + b₂ diag(f(u, I))`. -/
noncomputable def diffusion {d : ℕ} (a₁ a₂ b₂ : ℝ)
    (B₁ : Matrix (Fin d) (Fin d) ℝ) (u I : State d) : Matrix (Fin d) (Fin d) ℝ :=
  a₂ • Matrix.diagonal (fun _ => (1 : ℝ)) +
    b₂ • Matrix.diagonal (fun i => drift a₁ B₁ u I i)

/-- The diffusion increment under a common input. -/
noncomputable def diffusionIncrement {d : ℕ} (a₁ b₂ : ℝ) (ε : State d) :
    Matrix (Fin d) (Fin d) ℝ :=
  (a₁ * b₂) • Matrix.diagonal (fun i => ε i)

/-- The two-sided Frobenius-norm hypothesis, restricted to nonzero perturbations. -/
def DiffusionBound {d : ℕ} (a₁ a₂ b₂ : ℝ) : Prop :=
  ∀ ε : State d, ε ≠ 0 →
    a₂ * ‖ε‖ ≤ ‖diffusionIncrement a₁ b₂ ε‖ ∧
      ‖diffusionIncrement a₁ b₂ ε‖ ≤ (a₂ + b₂) * ‖ε‖

/-- Independent standard Brownian coordinates, adapted to `F`, with vector increments
independent of the past. -/
def IsWiener {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → State d) : Prop :=
  (∀ i : Fin d, IsBrownianReal (fun t ω => W t ω i) P) ∧
    iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) => W t ω i) P ∧
    Adapted F W ∧
    ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P

/-- A continuous adapted Itô solution from `u₀`. The drift is integrable along paths on
finite intervals, and the diffusion lies in the domain of the existing `L²` Itô integral
on each such interval. Since the diffusion is diagonal, coordinate `i` uses only `Wᵢ`.
There are no threshold resets or refractory periods. -/
def IsSolution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W I U : ℝ≥0 → Ω → State d)
    (a₁ a₂ b₂ : ℝ) (B₁ : Matrix (Fin d) (Fin d) ℝ) (u₀ : State d) : Prop :=
  Adapted F U ∧
    (∀ᵐ ω ∂P, Continuous (fun t => U t ω)) ∧
    (∀ (i : Fin d) (t : ℝ≥0), ∀ᵐ ω ∂P,
      IntervalIntegrable
        (fun s => drift a₁ B₁ (U s.toNNReal ω) (I s.toNNReal ω) i)
        volume (0 : ℝ) t) ∧
    (∀ (i : Fin d) (t : ℝ≥0), IsItoApproximable P F
      (fun s ω => diffusion a₁ a₂ b₂ B₁ (U s ω) (I s ω) i i) t) ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ i : Fin d,
      U t ω i = u₀ i +
        (∫ s in (0 : ℝ)..t, drift a₁ B₁ (U s.toNNReal ω) (I s.toNNReal ω) i) +
        itoIntegral P F (fun s ω => W s ω i)
          (fun s ω => diffusion a₁ a₂ b₂ B₁ (U s ω) (I s ω) i i) t ω

/-- The continuous-time sample exponent. Extended logarithms assign `-∞` to zero norm;
the totalized value at `t = 0` does not affect the limsup at infinity. -/
noncomputable def sampleExponent {d : ℕ} {Ω : Type*}
    (ε : ℝ≥0 → Ω → State d) (ω : Ω) : EReal :=
  limsup (fun t : ℝ≥0 => (((t : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (‖ε t ω‖₊ : ℝ≥0∞)) atTop

/-- Almost-sure exponential stability of the zero difference: for each fixed deterministic
initial pair and each pair of solutions with common input and noise, the exponent is negative
almost surely. The null set may depend on the pair. -/
def IsExponentiallyStable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W I : ℝ≥0 → Ω → State d)
    (a₁ a₂ b₂ : ℝ) (B₁ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (u₀ ε₀ : State d) (U V : ℝ≥0 → Ω → State d), ε₀ ≠ 0 →
    IsSolution P F W I U a₁ a₂ b₂ B₁ u₀ →
    IsSolution P F W I V a₁ a₂ b₂ B₁ (u₀ + ε₀) →
    ∀ᵐ ω ∂P, sampleExponent (fun t ω => V t ω - U t ω) ω < 0

/-- **Lyapunov-exponent bounds for noisy subthreshold LIF dynamics.** Two Itô solutions
from `u₀` and `u₀ + ε₀`, driven by the same input and Wiener process, have difference `ε`.
Under `DiffusionBound`, its sample exponent lies almost surely between
`a₁ - a₂²/2 - b₂² - 2 a₂ b₂` and `a₁ - a₂²/2 + b₂²/2 + a₂ b₂`.
A negative upper bound gives almost-sure exponential stability of the zero difference.

The common-input increments are `Δf = a₁ ε` and `Δg = a₁ b₂ diag(ε)`, with
`‖Δg‖F = |a₁| b₂ ‖ε‖`. In positive dimension the norm hypothesis is equivalent to
`a₂ ≤ b₂ |a₁| ≤ a₂ + b₂`. For common additive noise (`b₂ = 0`), the difference is
`exp(a₁ t) ε₀` and its exponent is exactly `a₁` when `ε₀ ≠ 0`; positive additive amplitude
violates the norm hypothesis. The LIF specialization is `a₁ = -1/τₘ`, `a₂ = σ`, `b₂ = 0`,
for `τₘ > 0` and `σ ≥ 0`.

Finite lower bounds require a nonzero initial perturbation: the identically zero difference
has exponent `-∞`. Almost-sure conclusions are for each fixed deterministic initial pair,
with the universal quantifiers outside `∀ᵐ`. The solution class uses the finite-interval
integrability and Itô-approximability domain conditions of `ProbabilityTheory.itoIntegral`;
no strong-existence or uniqueness theorem is assumed.

Sources: G. Ma, R. Yan, H. Tang, "Exploiting noise as a resource for computation and learning
in spiking neural networks", Patterns 4 (2023), 100831, Eqs. (5)–(9), (20)–(24), Theorem 1,
https://doi.org/10.1016/j.patter.2023.100831; X. Mao, Stochastic Differential Equations and
Applications, 2nd ed., Horwood, 2007, Chapter 4. -/
theorem_wanted noisy_lif_lyapunov_bounds {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W I : ℝ≥0 → Ω → State d)
    (hW : IsWiener P F W) (a₁ a₂ b₂ : ℝ) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (B₁ : Matrix (Fin d) (Fin d) ℝ) :
    (∀ u J ε : State d,
      drift a₁ B₁ (u + ε) J - drift a₁ B₁ u J = a₁ • ε ∧
        diffusion a₁ a₂ b₂ B₁ (u + ε) J - diffusion a₁ a₂ b₂ B₁ u J =
          diffusionIncrement a₁ b₂ ε) ∧
    (∀ ε : State d, ‖diffusionIncrement a₁ b₂ ε‖ = |a₁| * b₂ * ‖ε‖) ∧
    (DiffusionBound (d := d) a₁ a₂ b₂ ↔
      a₂ ≤ b₂ * |a₁| ∧ b₂ * |a₁| ≤ a₂ + b₂) ∧
    (DiffusionBound (d := d) a₁ a₂ b₂ →
      ∀ (u₀ ε₀ : State d) (U V : ℝ≥0 → Ω → State d), ε₀ ≠ 0 →
        IsSolution P F W I U a₁ a₂ b₂ B₁ u₀ →
        IsSolution P F W I V a₁ a₂ b₂ B₁ (u₀ + ε₀) →
        ∀ᵐ ω ∂P,
          ((a₁ - 1 / 2 * a₂ ^ 2 - b₂ ^ 2 - 2 * a₂ * b₂ : ℝ) : EReal) ≤
              sampleExponent (fun t ω => V t ω - U t ω) ω ∧
            sampleExponent (fun t ω => V t ω - U t ω) ω ≤
              ((a₁ - 1 / 2 * a₂ ^ 2 + 1 / 2 * b₂ ^ 2 + a₂ * b₂ : ℝ) : EReal)) ∧
    (DiffusionBound (d := d) a₁ a₂ b₂ →
      a₁ - 1 / 2 * a₂ ^ 2 + 1 / 2 * b₂ ^ 2 + a₂ * b₂ < 0 →
        IsExponentiallyStable P F W I a₁ a₂ b₂ B₁) ∧
    (b₂ = 0 →
      (0 < a₂ → ¬ DiffusionBound (d := d) a₁ a₂ b₂) ∧
      (∀ ε : State d, diffusionIncrement a₁ b₂ ε = 0) ∧
      ∀ (u₀ ε₀ : State d) (U V : ℝ≥0 → Ω → State d),
        IsSolution P F W I U a₁ a₂ b₂ B₁ u₀ →
        IsSolution P F W I V a₁ a₂ b₂ B₁ (u₀ + ε₀) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, V t ω - U t ω = Real.exp (a₁ * t) • ε₀) ∧
        (ε₀ ≠ 0 → ∀ᵐ ω ∂P,
          sampleExponent (fun t ω => V t ω - U t ω) ω = (a₁ : EReal)))

end WantedExt.Biology.NoisyLIFLyapunovWanted
