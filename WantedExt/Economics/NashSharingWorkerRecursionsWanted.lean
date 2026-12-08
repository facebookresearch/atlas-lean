/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.NashSharingWorkerRecursionsWanted

/-- Nash sharing and the hiring and shedding first-order conditions reduce the unemployment
and employment recursions. Write `a = η / (1 - η)`. For any probability measure `ν`
concentrated on `(Rv, ∞)`, with `Wh` integrable under `ν`, the unemployment recursion implies
`upsilon = b + β * upsilonNext + β * f * a * (c / q)`. For every separation probability
`s ∈ [0, 1]`, the employment recursion implies
`W0 = w + β * upsilonNext + β * a * (∫ _x in (Rv, ∞), c / q ∂μ) +
β * a * (∫ x in [R, Rv], J x ∂μ)`.

The probability measure `μ` represents `dG` and is concentrated on nonnegative productivity.
All integrals are Bochner integrals; the three productivity regions are `[0, R)`, `[R, Rv]`,
and `(Rv, ∞)`. These disjoint regions include threshold atoms exactly once, including when
`R = Rv`. Functions are represented on `ℝ`, with sharing and integrability imposed only on
their stated regions. All three regional sharing identities are assumed, not derived here.
They already incorporate marginal surplus `c / q` in hiring firms and `0` in shedding firms.

Source: M. W. L. Elsby and R. Michaels, "Marginal jobs, heterogeneous firms, and unemployment
flows", American Economic Journal: Macroeconomics 5(1):1–48, 2013,
https://doi.org/10.1257/mac.5.1.1, Mathematical Appendix, proof of Proposition 1,
the transitions (A2)–(A3) and (A4)–(A5). At a fixed firm size with positive hiring-tail mass,
the inner conditional law in (A2) is concentrated above that size's hiring threshold and
can serve as `ν`. The outer average in (A2) mixes laws with size-dependent thresholds;
it is not identified here with a law concentrated above one fixed `Rv`.
Peer-reviewed version:
https://www.pure.ed.ac.uk/ws/portalfiles/portal/8518753/ELSBY_2013_Marginal_jobs_heterogeneous_firms_and_unemployment_flows.pdf
-/
theorem_wanted nash_sharing_reduces_worker_recursions
    (η β c q f b upsilonNext R Rv : ℝ)
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 1) (hf : f ∈ Set.Icc 0 1)
    (hR : 0 ≤ R) (hRRv : R ≤ Rv)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nonnegative : ∀ᵐ x ∂μ, 0 ≤ x)
    (hν_hiring : ∀ᵐ x ∂ν, Rv < x)
    (J W Ws Wh : ℝ → ℝ)
    (hWs_integrable : IntegrableOn Ws (Set.Ico 0 R) μ)
    (hW_integrable : IntegrableOn W (Set.Icc R Rv) μ)
    (hWh_integrable : IntegrableOn Wh (Set.Ioi Rv) μ)
    (hJ_integrable : IntegrableOn J (Set.Icc R Rv) μ)
    (hWhν_integrable : Integrable Wh ν)
    (hHiring : ∀ x ∈ Set.Ioi Rv, Wh x - upsilonNext = η / (1 - η) * (c / q))
    (hShedding : ∀ x ∈ Set.Ico 0 R, Ws x = upsilonNext)
    (hFreezing : ∀ x ∈ Set.Icc R Rv, W x - upsilonNext = η / (1 - η) * J x) :
    (∀ (upsilon : ℝ)
      (hUnemployment : upsilon = b + β * ((1 - f) * upsilonNext + f * ∫ x, Wh x ∂ν)),
      upsilon = b + β * upsilonNext + β * f * (η / (1 - η)) * (c / q)) ∧
    (∀ (s : ℝ) (hs : s ∈ Set.Icc 0 1) (w W0 : ℝ)
      (hEmployment : W0 = w + β *
        ((∫ x in Set.Ico 0 R, s * upsilonNext + (1 - s) * Ws x ∂μ) +
          (∫ x in Set.Icc R Rv, W x ∂μ) + (∫ x in Set.Ioi Rv, Wh x ∂μ))),
      W0 = w + β * upsilonNext +
        β * (η / (1 - η)) * (∫ _x in Set.Ioi Rv, c / q ∂μ) +
        β * (η / (1 - η)) * (∫ x in Set.Icc R Rv, J x ∂μ))

end WantedExt.Economics.NashSharingWorkerRecursionsWanted
