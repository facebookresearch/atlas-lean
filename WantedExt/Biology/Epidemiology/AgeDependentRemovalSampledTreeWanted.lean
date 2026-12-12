/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Sampled epidemic trees with age-dependent removal

An epidemic is a splitting tree in which infectives transmit at rate `b`. At the end of an
infectious lifetime, an individual either recovers without being sampled, with probability `c1`
and lifetime law `V1`, or is removed and sampled, with probability `c2` and lifetime law `V2`.
The lifetime laws live on `ℝ≥0∞`, so they can put mass at `∞`; their support condition excludes
only `0`.

For a scale function `W` characterized by the Laplace transform of the unsampled contour process,
`C` and `U` are the convolution and its primitive used by Lambert, Alexander and Stadler. The
wanted theorem states their Theorem 6.3 as the existence of the subprobability law of the first
sampling time and a sub-Markov transition law for each preceding sampling time. The missing mass
is exactly the killing probability. The law of `(R,S)` is characterized by every tail rectangle
`{R > y, S ∈ A}`; when `V2` has a density, the first and transition laws have the source's
explicit densities. The two products below are the likelihood conditional on at least one sample
and its version with every transition conditioned on continuation.

Source: A. Lambert, H. K. Alexander and T. Stadler, "Phylogenetic analysis accounting for
age-dependent death and sampling with applications to epidemics", arXiv:1306.3427 (2013),
Theorem 6.3 and Corollary 6.4, https://doi.org/10.48550/arXiv.1306.3427.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeDependentRemovalSampledTreeWanted

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- Parameters of the age-dependent removal model. The probability laws `V1` and `V2` are
supported on `(0, ∞]`; an atom at `∞` represents an infectious period that never ends. -/
structure Model where
  /-- Transmission rate. -/
  b : ℝ
  /-- Probability of recovery without sampling. -/
  c1 : ℝ
  /-- Probability of removal with sampling. -/
  c2 : ℝ
  /-- Observation horizon. -/
  t : ℝ
  /-- Infectious-lifetime law conditional on recovery without sampling. -/
  V1 : Measure ℝ≥0∞
  /-- Infectious-lifetime law conditional on removal with sampling. -/
  V2 : Measure ℝ≥0∞
  /-- The transmission rate is positive. -/
  b_pos : 0 < b
  /-- The first outcome probability is nonnegative. -/
  c1_nonneg : 0 ≤ c1
  /-- The second outcome probability is nonnegative. -/
  c2_nonneg : 0 ≤ c2
  /-- Recovery without sampling and removal with sampling exhaust the outcomes. -/
  c1_add_c2 : c1 + c2 = 1
  /-- The observation horizon is positive. -/
  t_pos : 0 < t
  /-- `V1` is a probability measure. -/
  V1_univ : V1 univ = 1
  /-- `V2` is a probability measure. -/
  V2_univ : V2 univ = 1
  /-- `V1` assigns full mass to `(0, ∞]`. -/
  V1_support : V1 (Ioc 0 ⊤) = 1
  /-- `V2` assigns full mass to `(0, ∞]`. -/
  V2_support : V2 (Ioc 0 ⊤) = 1

/-- The killing rate `q = b c₂` of the contour process between sampled jumps. -/
def q (M : Model) : ℝ := M.b * M.c2

/-- `e^{-λr}` on the extended half-line, with the source's convention `e^{-λ∞} = 0`. -/
noncomputable def expNegExtended (lam : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 0 else Real.exp (-lam * r.toReal)

/-- The Laplace exponent
`ψ₁(λ) = λ - b c₁ ∫ (1 - e^{-λr}) P(V₁ ∈ dr)` of the contour process containing only
unsampled infectious lifetimes. -/
noncomputable def psi1 (M : Model) (lam : ℝ) : ℝ :=
  lam - M.b * M.c1 * ∫ r, (1 - expNegExtended lam r) ∂M.V1

/-- The finite, positive part of a lifetime law on `(0, ∞]`, pushed to real time. Its missing mass
is precisely the atom at `∞`. -/
noncomputable def finiteLifetimeLaw (V : Measure ℝ≥0∞) : Measure ℝ :=
  (V.restrict (Ioo 0 ⊤)).map ENNReal.toReal

/-- `W` is the `q`-scale function of the unsampled contour process: it vanishes before zero, is
nonnegative, and its Laplace transform is `1 / (ψ₁(λ) - q)` whenever the denominator is positive. -/
def IsScaleFunction (M : Model) (W : ℝ → ℝ) : Prop :=
  Measurable W ∧ (∀ x < 0, W x = 0) ∧ (∀ x, 0 ≤ W x) ∧
    ∀ lam, q M < psi1 M lam →
      IntegrableOn (fun x => Real.exp (-lam * x) * W x) (Ioi 0) ∧
        ∫ x in Ioi 0, Real.exp (-lam * x) * W x = 1 / (psi1 M lam - q M)

/-- `C₁⁽q⁾(z) = q ∫₀ᶻ W₁⁽q⁾(z-u) P(V₂ ∈ du)`. -/
noncomputable def C (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  q M * ∫ u in Ioc 0 z, W (z - u) ∂finiteLifetimeLaw M.V2

/-- `U₁⁽q⁾(z) = 1 + ∫₀ᶻ C₁⁽q⁾(s) ds`. -/
noncomputable def U (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..z, C M W s

/-- The probability `k(x) = U(t-x) / U(t)` that the sampled-tree chain is killed after a sample
at time `x`. -/
noncomputable def killProb (M : Model) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  U M W (M.t - x) / U M W M.t

/-- The probability `p = C(t) / (b U(t))` that at least one infective is sampled by time `t`. -/
noncomputable def nonemptyProb (M : Model) (W : ℝ → ℝ) : ℝ :=
  C M W M.t / (M.b * U M W M.t)

/-- The continuous part of the first-sampling-time law in Theorem 6.3. The other part is
`c₂ P(V₂ ∈ dz)`. -/
noncomputable def firstContinuousDensity (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  M.c2 * ∫ u in Ioc 0 z, deriv W (z - u) ∂finiteLifetimeLaw M.V2 -
    C M W z * C M W M.t / (M.b * U M W M.t)

/-- The first-sampling-time subprobability law in Theorem 6.3. Its mass is `p`, because the sampled
sequence is empty with probability `1-p`. -/
noncomputable def firstLaw (M : Model) (W : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal M.c2 • (finiteLifetimeLaw M.V2).restrict (Ioc 0 M.t) +
    (volume.restrict (Ioc 0 M.t)).withDensity
      (fun z => ENNReal.ofReal (firstContinuousDensity M W z))

/-- The density in `z` of `Pₓ(R > y, S ∈ dz)`. -/
noncomputable def transitionTailDensity (M : Model) (W : ℝ → ℝ)
    (x y z : ℝ) : ℝ :=
  C M W (z - y) * U M W (M.t - x) / U M W (M.t - y) -
    if x ≤ z then C M W (z - x) else 0

/-- When `V₂` has a density, the density
`f(x;y,z) = U(t-x)/U(t-y) [C'(z-y) - C(z-y) C(t-y)/U(t-y)]` of the transition law. -/
noncomputable def transitionDensity (M : Model) (W : ℝ → ℝ)
    (x y z : ℝ) : ℝ :=
  U M W (M.t - x) / U M W (M.t - y) *
    (deriv (C M W) (z - y) - C M W (z - y) * C M W (M.t - y) / U M W (M.t - y))

/-- When `V₂` has a density, the density
`g(z) = b⁻¹ [C'(z) - C(z) C(t)/U(t)]` of the first sampling time. -/
noncomputable def firstDensity (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv (C M W) z - C M W z * C M W M.t / U M W M.t) / M.b

/-- A sub-Markov law for sampled trees: `first` is the defective law of `S₁`, and `step x` is the
defective law of the next pair `(R,S)` after a sample at time `x`. -/
structure SampledTreeLaw where
  /-- Defective law of the first sampling time. -/
  first : Measure ℝ
  /-- Defective transition law of the next coalescence and sampling times. -/
  step : ℝ → Measure (ℝ × ℝ)
  /-- The first law has mass at most one. -/
  first_subprob : first univ ≤ 1
  /-- Every transition law has mass at most one. -/
  step_subprob : ∀ x, step x univ ≤ 1
  /-- Transition probabilities are measurable in the preceding sampling time. -/
  measurable_step : ∀ A, MeasurableSet A → Measurable fun x => step x A

/-- The transition law conditioned on the chain not being killed after state `x`. -/
noncomputable def conditionedStep (L : SampledTreeLaw) (M : Model) (W : ℝ → ℝ)
    (x : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 - killProb M W x))⁻¹ • L.step x

/-- The transition law written from the density `f`, supported on
`0 ≤ R < min(x,S)` and `S < t`. -/
noncomputable def transitionDensityLaw (M : Model) (W : ℝ → ℝ) (x : ℝ) :
    Measure (ℝ × ℝ) :=
  (volume.restrict {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < min x p.2 ∧ p.2 < M.t}).withDensity
    fun p => ENNReal.ofReal (transitionDensity M W x p.1 p.2)

/-- The first-time law written from the density `g`, supported on `(0,t]`. -/
noncomputable def firstDensityLaw (M : Model) (W : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 M.t)).withDensity fun z => ENNReal.ofReal (firstDensity M W z)

/-- The likelihood of an oriented sampled tree conditional on at least one sample:
`g(z₁) k(zₙ) / p · ∏ᵢ f(zᵢ₋₁; yᵢ,zᵢ)`. The argument has `n+1` samples and `n`
coalescence times, so it represents a nonempty tree. -/
noncomputable def sampledTreeLikelihood (M : Model) (W : ℝ → ℝ) {n : ℕ}
    (z : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  firstDensity M W (z 0) * killProb M W (z (Fin.last n)) / nonemptyProb M W *
    ∏ i, transitionDensity M W (z i.castSucc) (y i) (z i.succ)

/-- The likelihood after conditioning every transition on continuation, as in Corollary 6.4:
each transition density is divided by `1-k(zᵢ₋₁)`. -/
noncomputable def sampleCountConditionedLikelihood (M : Model) (W : ℝ → ℝ) {n : ℕ}
    (z : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  firstDensity M W (z 0) * killProb M W (z (Fin.last n)) / nonemptyProb M W *
    ∏ i, transitionDensity M W (z i.castSucc) (y i) (z i.succ) /
      (1 - killProb M W (z i.castSucc))

/-- **Coalescence and sampling times form a killed Markov chain** (Lambert, Alexander and Stadler
2013, Theorem 6.3 and Corollary 6.4). For the age-dependent removal model and its scale function,
there is a sub-Markov sampled-tree law whose first mass is the probability of any sample, whose
missing transition mass is the killing probability, and whose tail transitions have the displayed
scale-function density. Conditioned on continuation, each transition is normalized by `1-k(x)`.
If the finite part of `V₂` has a density, the first and transition laws have densities `g` and `f`;
the products `sampledTreeLikelihood` and `sampleCountConditionedLikelihood` are therefore the
source's two oriented-tree likelihoods.

Source: Lambert, Alexander and Stadler (2013), Theorem 6.3 and Corollary 6.4. -/
public theorem_wanted exists_sampledTreeLaw (M : Model) (W : ℝ → ℝ)
    (hW : IsScaleFunction M W) :
    ∃ L : SampledTreeLaw,
      L.first = firstLaw M W ∧
      L.first univ = ENNReal.ofReal (nonemptyProb M W) ∧
      (∀ x ∈ Ioc 0 M.t,
        L.step x univ = ENNReal.ofReal (1 - killProb M W x)) ∧
      (∀ x ∈ Ioc 0 M.t, ∀ y ∈ Ico 0 x, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo y M.t →
        L.step x (Ioi y ×ˢ A) =
          ∫⁻ z in A, ENNReal.ofReal (transitionTailDensity M W x y z) ∂volume) ∧
      (∀ x ∈ Ioc 0 M.t, killProb M W x < 1 →
        conditionedStep L M W x univ = 1) ∧
      ∀ v2 : ℝ → ℝ, Measurable v2 → (∀ z, 0 ≤ v2 z) →
        finiteLifetimeLaw M.V2 = volume.withDensity (fun z => ENNReal.ofReal (v2 z)) →
          L.first = firstDensityLaw M W ∧
            ∀ x ∈ Ioc 0 M.t, L.step x = transitionDensityLaw M W x

end WantedExt.Biology.Epidemiology.AgeDependentRemovalSampledTreeWanted
