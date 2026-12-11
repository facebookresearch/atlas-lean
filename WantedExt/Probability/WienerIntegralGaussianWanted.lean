/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Wanted: Wiener integrals of deterministic integrands are Gaussian

For a real Brownian motion `B` on `[0, T]` and deterministic measurable
`f₁, …, fₖ ∈ L²(0, T)`, the vector of Wiener integrals
`(∫₀ᵀ f₁ dB, …, ∫₀ᵀ fₖ dB)` is centered Gaussian with covariance
`(∫₀ᵀ fᵢ fⱼ)ᵢⱼ`, and each `∫₀ᵀ f dB` has law `N(0, ∫₀ᵀ f²)`.
For independent Brownian motions `Wʲ` on `[0, T]` and deterministic measurable
`gⱼ ∈ L²(0, T)`, the integrals `∫₀ᵀ gⱼ dWʲ` are independent with laws
`N(0, ∫₀ᵀ gⱼ²)`; for a single `f` they are i.i.d. with law `N(0, ∫₀ᵀ f²)`.

The integral is the repository's `L²` Itô integral `ProbabilityTheory.itoIntegral`,
and the target asks for (rather than assumes) `IsItoApproximable` for every
measurable `L²` integrand, plus almost-everywhere invariance, so every `L²` class
is covered through its measurable representatives. Brownian motion is
finite-horizon (`IsPreBrownianRealOn`): `B 0 = 0` a.s. with centered Gaussian
increments through `T`, adapted with increments independent of the past through
`T`; `[0, t]` follows from `f 1_[0, t]`.

## References

* J. van Neerven, *Stochastic Evolution Equations*, TU Delft OpenCourseWare,
  Lecture 6, "Stochastic integration I: the Wiener integral": Definition 6.2 and
  Propositions 6.3-6.4, Definition 6.5, Theorem 6.7, Example 6.12, Theorem 6.14,
  Definition 6.15.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExt.Probability.WienerIntegralGaussianWanted

/-- A process `B` is **pre-Brownian on `[0, T]`** if `B 0 = 0` a.s. and every increment
`B t - B s` with `s ≤ t ≤ T` is centered Gaussian with variance `t - s`: the finite-horizon
analogue of `IsPreBrownianReal` (cf. `IsPreBrownianReal.hasLaw_sub`). -/
def IsPreBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (T : ℝ≥0) : Prop :=
  (∀ᵐ ω ∂P, B 0 ω = 0) ∧
    ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P

/-- **Wiener integrals of deterministic integrands are Gaussian.** Let `B` be pre-Brownian on
`[0, T]`, adapted to `F` through `T` with increments independent of the past through `T`, and
`fᵢ ∈ L²(0, T)` deterministic and measurable. Then each `fᵢ` is Itô-approximable, the vector of
Itô integrals is centered Gaussian with covariance `∫ fᵢ fⱼ`, and each integral has law
`N(0, ∫ f²)`. For motions `Wʲ` pre-Brownian on `[0, T]` with the same filtration hypotheses,
independent through `T`, and deterministic measurable `gⱼ ∈ L²(0, T)`, the integrals `∫ gⱼ dWʲ`
are independent with laws `N(0, ∫ gⱼ²)` (hence i.i.d. for constant `g`). The integral depends
only on the `L²` class: a.e.-equal measurable integrands give a.e.-equal integrals.

Source: J. van Neerven, *Stochastic Evolution Equations*, Lecture 6, “Stochastic integration I: the
Wiener integral” (2010), for the classical Wiener integral. -/
theorem_wanted wiener_integral_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T : ℝ≥0} :
    (∀ (k : ℕ) (B : ℝ≥0 → Ω → ℝ) (f : Fin k → ℝ → ℝ)
      (hB : IsPreBrownianRealOn B P T)
      (hBF : ∀ t : ℝ≥0, t ≤ T → Measurable[F t] (B t))
      (hBInd : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
      (hf_meas : ∀ i, Measurable (f i))
      (hf_mem : ∀ i, MemLp (f i) 2 (volume.restrict (Set.Ioc (0:ℝ) T))),
      (∀ i, IsItoApproximable P F (fun u _ ↦ f i u) T) ∧
      HasGaussianLaw (fun ω i ↦ itoIntegral P F B (fun u _ ↦ f i u) T ω) P ∧
      (∀ i, ∫ ω, itoIntegral P F B (fun u _ ↦ f i u) T ω ∂P = 0) ∧
      (∀ i j, cov[itoIntegral P F B (fun u _ ↦ f i u) T,
        itoIntegral P F B (fun u _ ↦ f j u) T; P] =
        ∫ t in Set.Ioc (0:ℝ) T, f i t * f j t ∂volume) ∧
      (∀ i, HasLaw (itoIntegral P F B (fun u _ ↦ f i u) T)
        (gaussianReal 0 (∫ t in Set.Ioc (0:ℝ) T, (f i t)^2 ∂volume).toNNReal) P))
    ∧
    (∀ (W : ℕ → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ → ℝ)
      (hW : ∀ j, IsPreBrownianRealOn (W j) P T)
      (hWF : ∀ (j : ℕ) (t : ℝ≥0), t ≤ T → Measurable[F t] (W j t))
      (hWInd : ∀ (j : ℕ) (s t : ℝ≥0), s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ W j t ω - W j s ω) inferInstance) (F s) P)
      (hWindep : iIndepFun (fun j ω t ↦ W j (min t T) ω) P)
      (hg_meas : ∀ j, Measurable (g j))
      (hg_mem : ∀ j, MemLp (g j) 2 (volume.restrict (Set.Ioc (0:ℝ) T))),
      (∀ j, IsItoApproximable P F (fun u _ ↦ g j u) T) ∧
      iIndepFun (fun j ω ↦ itoIntegral P F (W j) (fun u _ ↦ g j u) T ω) P ∧
      (∀ j, HasLaw (itoIntegral P F (W j) (fun u _ ↦ g j u) T)
        (gaussianReal 0 (∫ t in Set.Ioc (0:ℝ) T, (g j t)^2 ∂volume).toNNReal) P))
    ∧
    (∀ (B : ℝ≥0 → Ω → ℝ) (a b : ℝ → ℝ)
      (hB : IsPreBrownianRealOn B P T)
      (hBF : ∀ t : ℝ≥0, t ≤ T → Measurable[F t] (B t))
      (hBInd : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
      (ha_meas : Measurable a) (hb_meas : Measurable b)
      (ha_mem : MemLp a 2 (volume.restrict (Set.Ioc (0:ℝ) T)))
      (hab : a =ᵐ[volume.restrict (Set.Ioc (0:ℝ) T)] b),
      IsItoApproximable P F (fun u _ ↦ b u) T ∧
      itoIntegral P F B (fun u _ ↦ a u) T =ᵐ[P]
        itoIntegral P F B (fun u _ ↦ b u) T)

end MathlibExt.Probability.WienerIntegralGaussianWanted
