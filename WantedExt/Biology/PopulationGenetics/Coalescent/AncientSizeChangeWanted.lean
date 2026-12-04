/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange

/-!
# Detecting a population-size change confined to an ancient window

J. Kim, E. Mossel, M. Z. Rácz and N. Ross, *Can one hear the shape of a population history?*,
Theoretical Population Biology 100 (2015), 26–38, doi:10.1016/j.tpb.2014.12.002.
Numbering below refers to arXiv:1402.2424v2.

In §3.3 the advantage is the ordinary (set-supremum) total variation of the observation laws.
Thus `optimal_testError` converts these bounds into error bounds for every measurable classifier
under equal prior odds, with equality at an optimal test. The hypotheses concern *exact* times
for a pair at each independent locus. The two alternatives agree before and after the window.
The reference scale is the background size at zero, also when the window starts at zero.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange

namespace WantedExt.Biology.PopulationGenetics.Coalescent.AncientSizeChangeWanted

/-- **Ancient-window testing bound** (Kim–Mossel–Rácz–Ross, Theorem 1.1, (1.1)). For `L`
independent observations, the squared total variation is at most twice `L` times the chance
of reaching the window times the finite-window contrast: `TV² ≤ 2L exp(−D) F`, with
`D = ∫₀ᵀ 1/N(t) dt` and `F = (1 − exp(−S(a+b)/(2N₀ab))) (√a − √b)²/(a+b)`, `N₀ = N(0)`.
Every equal-prior classifier has error at least `(1 - TV)/2` and success at most `(1 + TV)/2`.
Equation (1.2) follows by `Window.windowFactor_le_min`. The pair times are finite almost surely:
if a history has finite total integrated inverse size, no probability law on `ℝ` has its stated
survival curve; such histories would require allowing a time of `+∞`. -/
theorem_wanted ancientWindow_tv_sq_le (w : Window) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L : ℕ) :
    totalVariationDist (sampleLaw P L) (sampleLaw Q L) ^ 2 ≤
      2 * L * Real.exp (-cumRate w.size w.start) * w.windowFactor

/-- **Survivor-count testing bound** (Kim–Mossel–Rácz–Ross, Theorem 2.4). Condition both joint
laws of the entire sample on exactly `ell` pairs surviving to `w.start`, an event of positive
probability. Its probability is the same under either hypothesis (`countEvent_mass_eq`), so
the prior odds remain equal. Writing `Pℓ` and `Qℓ` for the two full sample laws conditioned on
this event, `TV(Pℓ,Qℓ)² ≤ 2ℓ (√b − √a)²/(a+b)`, with `ℓ` the realized count, not the total
number of loci. This uses probability laws of finite pair times on `ℝ`: a history with finite
total integrated inverse size has a positive limiting survival probability and admits no such
law. -/
theorem_wanted survivorCount_tv_sq_le (w : Window) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsPairTimeLaw (w.history w.a) P)
    (hQ : IsPairTimeLaw (w.history w.b) Q) (L ell : ℕ)
    (hobs : sampleLaw P L (countEvent L w.start ell) ≠ 0) :
    totalVariationDist (cond (sampleLaw P L) (countEvent L w.start ell))
        (cond (sampleLaw Q L) (countEvent L w.start ell)) ^ 2 ≤
      2 * ell * ((√w.b - √w.a) ^ 2 / (w.a + w.b))

end WantedExt.Biology.PopulationGenetics.Coalescent.AncientSizeChangeWanted
