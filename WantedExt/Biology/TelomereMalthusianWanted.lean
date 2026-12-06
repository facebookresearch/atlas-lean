/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Malthusian behaviour of the typed telomere branching model
-/

@[expose] public section

namespace WantedExt.Biology.TelomereMalthusianWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal unitInterval

/-- Independent uniform coordinates for each proposal: waiting time, acceptance, and child type. -/
abbrev LineageNoise := (ℕ × Fin 3) → unitInterval

/-- The product probability law of the lineage's uniform coordinates. -/
noncomputable def lineageNoiseLaw : Measure LineageNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 3 => (volume : Measure unitInterval))

/-- An exponential waiting time of rate `B > 0`, generated from a uniform coordinate.
The logarithm and division are totalized at endpoints and at `B = 0`. -/
noncomputable def proposalWait (B : ℝ≥0) (u : unitInterval) : ℝ≥0 :=
  Real.toNNReal (-Real.log (u : ℝ) / (B : ℝ))

/-- Absolute time of proposal `n`, with proposal zero representing the initial state. -/
noncomputable def proposalTime (B : ℝ≥0) (ω : LineageNoise) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 => proposalTime B ω n + proposalWait B (ω (n, 0))

/-- Type and age after `n` proposals. At each proposal the age advances by its waiting time;
with probability `b / B` the type is drawn using `draw` and the age is reset to zero.
Under a measurable uniform sampler for the child kernel and `0 < B`, `b ≤ B`, this is
uniformization of the lineage process with jump rate `b`. -/
noncomputable def proposalState {S : Type*} (b : S × ℝ≥0 → ℝ≥0)
    (draw : S × ℝ≥0 → unitInterval → S) (B : ℝ≥0) (x : S × ℝ≥0)
    (ω : LineageNoise) : ℕ → S × ℝ≥0
  | 0 => x
  | n + 1 =>
      let y := proposalState b draw B x ω n
      let z := (y.1, y.2 + proposalWait B (ω (n, 0)))
      if (ω (n, 1) : ℝ) < (b z : ℝ) / (B : ℝ) then (draw z (ω (n, 2)), 0) else z

/-- The auxiliary type–age process at time `t`, starting at `x`: age grows at unit speed
between accepted proposals and jumps to a child of age zero at rate `b`.
The first proposal strictly after `t` selects the current segment. If no such proposal exists,
use the deterministic age flow; for `B > 0` this exceptional set has product probability zero. -/
noncomputable def lineage {S : Type*} (b : S × ℝ≥0 → ℝ≥0)
    (draw : S × ℝ≥0 → unitInterval → S) (B : ℝ≥0) (x : S × ℝ≥0)
    (t : ℝ≥0) (ω : LineageNoise) : S × ℝ≥0 := by
  classical
  exact if h : ∃ n : ℕ, t < proposalTime B ω (n + 1) then
    let n := Nat.find h
    let y := proposalState b draw B x ω n
    (y.1, y.2 + (t - proposalTime B ω n))
  else (x.1, x.2 + t)

/-- The Feynman–Kac measure `δₓ Rₜ`: push forward the lineage's noise law weighted by
`exp (∫₀ᵗ b(Zᵤ) du)` under its type–age state at time `t`. -/
noncomputable def feynmanKac {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (draw : S × ℝ≥0 → unitInterval → S)
    (B t : ℝ≥0) (x : S × ℝ≥0) : Measure (S × ℝ≥0) :=
  Measure.map (lineage b draw B x t)
    (lineageNoiseLaw.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (∫ u in Set.Icc (0 : ℝ≥0) t, (b (lineage b draw B x u ω) : ℝ)
        ∂(Measure.comap ((↑) : ℝ≥0 → ℝ) volume)))))

/-- Mean offspring measure of a newborn of type `s`: children born at parental age `a`
have intensity `b(s,a) γ(s,a)(dr) da`. In the source, offspring are independent Poisson
point measures with this intensity. -/
noncomputable def offspringMean {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) (s : S) : Measure (S × ℝ≥0) :=
  ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).withDensity (fun a => (b (s, a) : ℝ≥0∞))).bind
    (fun a => Measure.map (fun r => (r, a)) (γ (s, a)))

/-- Discounted reproduction measure `μ_λ(s,dr×du) = exp(-λu) μ(s,dr×du)`. -/
noncomputable def discountedMean {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) (lam : ℝ) (s : S) :
    Measure (S × ℝ≥0) :=
  (offspringMean b γ s).withDensity (fun y => ENNReal.ofReal (Real.exp (-lam * (y.2 : ℝ))))

/-- Discounted generation measures, starting with `δ_(s,0)` and translating each child's
relative birth time by its parent's birth time. On rectangles this is exactly
`μ_λ^(n+1)(s,A×B) = ∫ μ_λ(r,A×(B-u)) μ_λ^n(s,dr×du)`. -/
noncomputable def generationMean {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) (lam : ℝ) (s : S) :
    ℕ → Measure (S × ℝ≥0)
  | 0 => Measure.dirac (s, 0)
  | n + 1 => (generationMean b γ lam s n).bind
      (fun x => Measure.map (fun y => (y.1, x.2 + y.2)) (discountedMean b γ lam x.1))

/-- The renewal measure `ν_λ = ∑ₙ μ_λ^n`, including generation zero. -/
noncomputable def renewalMean {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) (lam : ℝ) (s : S) :
    Measure (S × ℝ≥0) :=
  Measure.sum (generationMean b γ lam s)

/-- The infimum of discounts giving finite renewal mass for at least one initial type.
The real infimum is totalized outside the source's Malthusian regime. -/
noncomputable def malthusianParameter {S : Type*} [MeasurableSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) : ℝ :=
  sInf {lam : ℝ | ∃ s : S, renewalMean b γ lam s Set.univ < ⊤}

/-- **Malthusian behaviour of the typed telomere branching model.** On a nonempty compact
Polish type space with its Borel σ-algebra, the measurable rate is bounded by `B > 0`,
vanishes above `aMax`, and is positive throughout the common window `[bMin,bMax]`,
where `bMin < bMax`. The child probability kernel has an everywhere positive, jointly
continuous density relative to `π`. The source's Polish-space condition and the strict
inequality between fertile-window endpoints are written explicitly here. Continuity of `b`,
used to obtain a positive uniform fertile-window lower bound in Appendix B.1, is also explicit.

`draw` is a jointly measurable uniform realization of the child kernel; this specifies
its sampling representation, with three independent uniforms at each thinning proposal.
The resulting lineage has deterministic unit-speed ageing and jumps to age-zero children
at rate `b`, and `feynmanKac` is its exponentially weighted transition measure.

There are a measurable nonnegative amplitude `η`, a real exponent `lambda0`, positive constants
`lambda1,C`, and a probability profile `Υ` giving the uniform exponential total-variation bound
for every nonnegative time and initial type–age state. Extended total variation is used so
that the bound also requires finite measures. If `lambda0 < 0`, the renewal-defined Malthusian
parameter is `-lambda0`. The stable profile is convergence of normalized mean type–age measures
for initial states with positive amplitude; no almost-sure population convergence is asserted.

Source: A. Benetos, O. Coudray, A. Gégout-Petit, L. Lenôtre, S. Toupance and D. Villemonais,
"A branching model for intergenerational telomere length dynamics", Journal of Mathematical
Biology 90 (2025), 21, https://doi.org/10.1007/s00285-025-02185-1.
Numbering follows arXiv:2311.09678, Sections 2–3, Propositions 1–5, Corollary 1,
Theorem 1 and its mean-population interpretation in Corollary 2. -/
theorem_wanted telomere_malthusian {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [CompactSpace S] [Nonempty S] [MeasurableSpace S] [BorelSpace S]
    (b : S × ℝ≥0 → ℝ≥0) (γ : Kernel (S × ℝ≥0) S) [IsMarkovKernel γ]
    (π : Measure S) (g : (S × ℝ≥0) × S → ℝ≥0)
    (B aMax bMin bMax : ℝ≥0) (hb : Measurable b) (hbContinuous : Continuous b)
    (hB : 0 < B)
    (hbounded : ∀ x, b x ≤ B) (hsupport : ∀ s a, aMax < a → b (s, a) = 0)
    (hwindow : bMin < bMax)
    (hfertile : ∀ s a, a ∈ Set.Icc bMin bMax → 0 < b (s, a))
    (hg : Continuous g) (hpositive : ∀ x s, 0 < g (x, s))
    (hdensity : ∀ x, γ x = π.withDensity (fun s => (g (x, s) : ℝ≥0∞)))
    (draw : S × ℝ≥0 → unitInterval → S)
    (hdraw : Measurable (Function.uncurry draw))
    (hdrawLaw : ∀ x, Measure.map (draw x) (volume : Measure unitInterval) = γ x) :
    ∃ (η : S × ℝ≥0 → ℝ≥0) (lambda0 lambda1 C : ℝ) (Υ : Measure (S × ℝ≥0)),
      Measurable η ∧ 0 < lambda1 ∧ 0 < C ∧ IsProbabilityMeasure Υ ∧
      (∀ (t : ℝ≥0) (x : S × ℝ≥0),
        etvDist (ENNReal.ofReal (Real.exp (lambda0 * (t : ℝ))) • feynmanKac b draw B t x)
          ((η x : ℝ≥0∞) • Υ) ≤ ENNReal.ofReal (C * Real.exp (-lambda1 * (t : ℝ)))) ∧
      (lambda0 < 0 → malthusianParameter b γ = -lambda0 ∧
        ∀ x : S × ℝ≥0, 0 < η x →
          Tendsto (fun t : ℝ≥0 => tvDist
            ((feynmanKac b draw B t x Set.univ)⁻¹ • feynmanKac b draw B t x) Υ)
            atTop (𝓝 0))

end WantedExt.Biology.TelomereMalthusianWanted
