/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section

namespace WantedExt.Economics.SuperhedgingPriceWanted

open MeasureTheory
open scoped ENNReal

noncomputable def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i, 0 ≤ x i}

noncomputable def superhedgingExcess (d : ℕ) (P : Measure (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) : Set ℝ :=
  {x : ℝ | ∃ H : Fin d → ℝ, ∀ᵐ r ∂P, x + ∑ i, H i * (r i - 1) ≥ g r}

noncomputable def martingaleMeasures (d : ℕ) : Set (Measure (Fin d → ℝ)) :=
  {Q : Measure (Fin d → ℝ) | IsProbabilityMeasure Q ∧ Q (nonnegOrthant d)ᶜ = 0 ∧
    (∀ i, Integrable (fun r : Fin d → ℝ => r i) Q) ∧
    (fun i => ∫ r, r i ∂Q) = (1 : Fin d → ℝ)}

def noArbitrage (d : ℕ) (P : Measure (Fin d → ℝ)) : Prop :=
  ∃ Q ∈ martingaleMeasures d, Q.AbsolutelyContinuous P ∧ P.AbsolutelyContinuous Q

noncomputable def concaveEnvelopeOn (d : ℕ) (g : (Fin d → ℝ) → ℝ)
    (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) : EReal :=
  sInf ((fun y : ℝ => (y : EReal)) ''
    {y : ℝ | ∃ u : (Fin d → ℝ) → ℝ, ConcaveOn ℝ (nonnegOrthant d) u ∧
      UpperSemicontinuousOn u (nonnegOrthant d) ∧ (∀ a ∈ A, u a ≥ g a) ∧ u x = y})

noncomputable def concaveEnvelopeAE (d : ℕ) (P : Measure (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : EReal :=
  sInf ((fun y : ℝ => (y : EReal)) ''
    {y : ℝ | ∃ u : (Fin d → ℝ) → ℝ, ConcaveOn ℝ (nonnegOrthant d) u ∧
      UpperSemicontinuousOn u (nonnegOrthant d) ∧ (∀ᵐ a ∂P, u a ≥ g a) ∧ u x = y})

noncomputable def empiricalMeasure (d N : ℕ) (r : Fin N → (Fin d → ℝ)) :
    Measure (Fin d → ℝ) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (r i)

noncomputable def pluginEstimator (d N : ℕ) (r : Fin N → (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) ''
    superhedgingExcess d (empiricalMeasure d N r) g)

/-- **One-period superhedging price of a return distribution.** In a one-period market
with `d` risky assets and riskless rate `0`, the vector of gross returns `r = S_{t+1}/S_t`
(componentwise) takes values in `ℝ₊^d` and has law `P`. For a Borel payoff
`g : ℝ₊^d → ℝ`, the `P`-almost sure superhedging price is the extended-real infimum
of the capitals `x` for which some static hedge `H ∈ ℝ^d` superreplicates `g`
`P`-almost surely:
`π_P(g) = sInf ((fun x : ℝ => (x : EReal)) '' superhedgingExcess d P g)`,
where `∑ i, H i * (r i - 1)` is the inner product `H ⬝ᵥ (r - 1)` with `1` the all-ones
vector. The infimum is taken in `EReal`: it is `+∞` when no capital superhedges `g`
and `-∞` when the feasible capitals are unbounded below (arbitrage). The price equals
the `P`-almost surely closed concave envelope at `𝟙`: `π_P(g) = ĝ_P(𝟙)`. Given
`N > 0` observed nonnegative returns with empirical measure `P̂_N` (a probability
measure supported on `ℝ₊^d`), the plugin estimator `π̂_N(g) = π_{P̂_N}(g)` equals
`ĝ_A(𝟙)` for `A = {r₁, …, r_N}`. `P` is a probability measure supported on the
nonnegative orthant (`hP`), and `g` is Borel (`hg`).

Source: J. Obłój and J. Wiesel, "Robust estimation of superhedging prices",
_The Annals of Statistics_ 49(1):508–530, 2021, https://doi.org/10.1214/20-AOS1966,
read from arXiv:1807.04211v3, Section 1, (1.1) and the definition of no arbitrage;
Section 2, (2.1), Definition 2.3 and (2.3); the notation paragraph for `ℳ`. -/
def_wanted superhedgingPrice (d : ℕ) (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P]
    (hP : P (nonnegOrthant d)ᶜ = 0) (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) :
    {π : EReal // π = sInf ((fun x : ℝ => (x : EReal)) '' superhedgingExcess d P g)
      ∧ π = concaveEnvelopeAE d P g (1 : Fin d → ℝ)
      ∧ ∀ (N : ℕ) (r : Fin N → (Fin d → ℝ)),
          0 < N → (∀ i, r i ∈ nonnegOrthant d) →
          IsProbabilityMeasure (empiricalMeasure d N r)
          ∧ (empiricalMeasure d N r) (nonnegOrthant d)ᶜ = 0
          ∧ pluginEstimator d N r g = sInf ((fun x : ℝ => (x : EReal)) ''
              superhedgingExcess d (empiricalMeasure d N r) g)
          ∧ concaveEnvelopeAE d (empiricalMeasure d N r) g (1 : Fin d → ℝ)
              = concaveEnvelopeOn d g (Set.range r) (1 : Fin d → ℝ)
          ∧ pluginEstimator d N r g
              = concaveEnvelopeOn d g (Set.range r) (1 : Fin d → ℝ)}

end WantedExt.Economics.SuperhedgingPriceWanted
