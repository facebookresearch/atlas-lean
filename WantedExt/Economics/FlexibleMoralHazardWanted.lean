/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace WantedExt.Economics.FlexibleMoralHazardWanted

/-- Measurable, bounded, nonnegative wages on the output set. -/
def WageContract (X : Set ℝ≥0) :=
  {w : X → ℝ≥0 // Measurable w ∧ BddAbove (range w)}

-- The binary mixture `(1 - ε) μ + ε ν` as the existing `mixture` on `Fin 2`.
private noncomputable def binaryMixture (X : Set ℝ≥0)
    (μ ν : ProbabilityMeasure X) (ε : unitInterval) : ProbabilityMeasure X :=
  MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture
    (fun i : Fin 2 => ![unitInterval.toNNReal (unitInterval.symm ε), unitInterval.toNNReal ε] i)
    (by simp [Fin.sum_univ_two, unitInterval.toNNReal_symm_add_toNNReal])
    ![μ, ν]

/-- Bundles the five unconstrained fields whose intended meaning is imposed by
`flexibleMoralHazard`: `utility : ProbabilityMeasure X → WageContract X → ℝ`,
a two-place predicate `incentiveCompatible` on distribution and contract pairs,
a one-place predicate `implementable` on distributions, and two propositions
`monotoneCost` and `smoothCost`. The structure puts no constraint on them;
`flexibleMoralHazard` fixes the fields by its defining equations. -/
structure ContractModelData (X : Set ℝ≥0) where
  utility : ProbabilityMeasure X → WageContract X → ℝ
  incentiveCompatible : ProbabilityMeasure X → WageContract X → Prop
  implementable : ProbabilityMeasure X → Prop
  monotoneCost : Prop
  smoothCost : Prop

/-- **Flexible moral hazard problem.** The agent chooses any Borel probability measure on
a nonempty compact set of nonnegative outputs, at a nonnegative cost continuous for weak
convergence and convex under binary probability mixtures. Money utility is strictly
increasing, continuous, unbounded above, and zero at zero; contracts are measurable bounded
nonnegative wages. The defining equations specify U(μ, w) = ∫ u(w x) dμ − C μ, μ is w-IC
iff U(ν, w) ≤ U(μ, w) for every ν, and μ is implementable iff it is w-IC for some wage
contract w.
Monotone cost means that if μ puts no more mass than μ' on every lower set of outputs at
most t, then C μ' is at most C μ: μ dominates μ' when μ{x ≤ t} ≤ μ'{x ≤ t} for every real
t, and then C μ' ≤ C μ. Smooth cost means that every μ has a continuous c : X → ℝ such
that, for every μ', the difference quotient of C along the mixture tends to ∫ c dμ' − ∫ c dμ
as ε tends to 0 from the right in [0, 1]: (C((1-ε)μ+εμ') − C μ)/ε → ∫ c dμ' − ∫ c dμ as ε
decreases to 0, for every μ'.

The output subtype carries its inherited Borel structure. The binary mixture
`(1 - ε) μ + ε ν` is the existing finite mixture on `Fin 2` with weights `(1 - ε, ε)`.
Smoothness uses weights in `[0, 1]` approaching zero strictly from the right, and the
signed integral is a difference of integrals.

Source: G. Georgiadis, D. Ravid and B. Szentes, “Flexible moral hazard problems”,
Econometrica 92(2) (2024), 387–409, Section 2, https://doi.org/10.3982/ecta21383. -/
def_wanted flexibleMoralHazard (X : Set ℝ≥0) (hX : IsCompact X) (hXne : X.Nonempty)
    (C : ProbabilityMeasure X → ℝ≥0) (hCcontinuous : Continuous C)
    (hCconvex : ∀ (μ ν : ProbabilityMeasure X) (ε : unitInterval),
      (C (binaryMixture X μ ν ε) : ℝ) ≤
        (1 - (ε : ℝ)) * (C μ : ℝ) + (ε : ℝ) * (C ν : ℝ))
    (u : ℝ≥0 → ℝ) (hustrict : StrictMono u) (hucontinuous : Continuous u)
    (huunbounded : ¬ BddAbove (range u)) (hu0 : u 0 = 0) :
    {p : ContractModelData X //
      (∀ (μ : ProbabilityMeasure X) (w : WageContract X),
        p.utility μ w = (∫ x, u (w.val x) ∂(μ : Measure X)) - (C μ : ℝ)) ∧
      (∀ (μ : ProbabilityMeasure X) (w : WageContract X),
        p.incentiveCompatible μ w ↔
          ∀ ν : ProbabilityMeasure X, p.utility ν w ≤ p.utility μ w) ∧
      (∀ μ : ProbabilityMeasure X,
        p.implementable μ ↔ ∃ w : WageContract X, p.incentiveCompatible μ w) ∧
      (p.monotoneCost ↔ ∀ μ μ' : ProbabilityMeasure X,
        (∀ t : ℝ,
          (μ : Measure X) {x : X | ((x.val : ℝ≥0) : ℝ) ≤ t} ≤
            (μ' : Measure X) {x : X | ((x.val : ℝ≥0) : ℝ) ≤ t}) →
        C μ' ≤ C μ) ∧
      (p.smoothCost ↔ ∀ μ : ProbabilityMeasure X,
        ∃ c : X → ℝ, Continuous c ∧ ∀ μ' : ProbabilityMeasure X,
          Tendsto
            (fun ε : unitInterval =>
              ((C (binaryMixture X μ μ' ε) : ℝ) - (C μ : ℝ)) / (ε : ℝ))
            (𝓝[>] (0 : unitInterval))
            (𝓝 ((∫ x, c x ∂(μ' : Measure X)) - ∫ x, c x ∂(μ : Measure X))))}

end WantedExt.Economics.FlexibleMoralHazardWanted
