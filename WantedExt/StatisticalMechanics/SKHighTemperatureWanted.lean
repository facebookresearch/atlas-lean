/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from `lean/ComparatorChallenges/SKHighTemperature.lean` in
OpenAI's `openai/math`, revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (the repository credits its artifacts to an unnamed OpenAI model).
Adapted portions: `skGibbsMeasure` (from `mass` at zero field), `skHeatBathEnergy` (from
`dirichlet` with `conditionalExpectation`), and the statement of
`gaussianSKHeatBath_highTemperature` (from `poincareEvent`, `discreteGap` and `MainStatement`).
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SpinGlass.GaussianSKHeatBath
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # High-temperature SK heat-bath Poincaré and gap bounds

## References

* M. Talagrand, *The Parisi formula*, Ann. of Math. 163 (2006), 221–263, Section 1, (1.1) and
  (1.14): the Sherrington–Kirkpatrick model and its Gibbs weights.
* The definitions `skGibbsMeasure` and `skHeatBathEnergy` follow the formal statement in the
  openai/math repository (`lean/ComparatorChallenges/SKHighTemperature.lean` at commit 3344da59,
  lines 17–51):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L17-L51
-/

@[expose] public section

open Filter MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.SherringtonKirkpatrick
open scoped BigOperators Topology

namespace WantedExt.StatisticalMechanics

/-- **SK Gibbs measure.** For $n$ sites with $0 < n$ and a real coupling $W_{ij}$ for each
pair of sites $i < j$ in `Fin n`, the zero-field Sherrington–Kirkpatrick Gibbs measure on the
configurations `Fin n → Bool`, with the inverse temperature absorbed into $W$: the probability
measure that gives a configuration $x$ the mass
$\exp\big(\sum_{i<j}W_{ij}\sigma_i\sigma_j\big)/Z_W$, where $\sigma_i$ is `spin (x i)`, equal to
$1$ if $x_i$ is true and to $-1$ otherwise, and $Z_W$ is the sum of these exponentials over all
configurations.

This definition follows the formal statement in the openai/math repository (`mass` at zero
field in `lean/ComparatorChallenges/SKHighTemperature.lean` at commit 3344da59, lines 17–32):
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L17-L32

Source: M. Talagrand, *The Parisi formula*, Ann. of Math. 163 (2006), 221–263, Section 1,
(1.1) and (1.14), for the model on $\{-1, 1\}^N$ and its Gibbs weights $\exp H_N(\sigma)$,
written, as he says, without "the convention of physics to put a minus sign in front of the
Hamiltonian". -/
noncomputable def skGibbsMeasure (n : ℕ) (hn : 0 < n)
    (W : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Measure (Fin n → Bool) :=
  (PMF.ofFintype (fun x => ENNReal.ofReal ((gaussianSKHeatBath n hn 1).gibbs W x)) (by
    simpa only [(gaussianSKHeatBath n hn 1).gibbs_sum W,
      ENNReal.ofReal_one] using
      (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun x _ => ((gaussianSKHeatBath n hn 1).gibbs_pos W x).le)).symm)).toMeasure

/-- **Site conditional deviations under the SK Gibbs measure.** For $n$ sites with $0 < n$,
couplings $W$ as in `skGibbsMeasure`, and a real function $f$ on the configurations
`Fin n → Bool`, with $\mu$ the SK Gibbs measure `skGibbsMeasure n hn W`: the sum over the sites
$i$ of the $\mu$-mean of the squared deviation of $f$ from its $\mu$-conditional expectation
given the other coordinates $x_j$, $j \ne i$, of the configuration $x$, that is
$\sum_i \int \big(f - \mathbb{E}_\mu[f \mid x_j,\ j \ne i]\big)^2 \, d\mu$.

This definition follows the formal statement in the openai/math repository (`dirichlet` at zero
field, with `conditionalExpectation`, in `lean/ComparatorChallenges/SKHighTemperature.lean` at
commit 3344da59, lines 43–51):
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L43-L51 -/
noncomputable def skHeatBathEnergy (n : ℕ) (hn : 0 < n)
    (W : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  let μ := skGibbsMeasure n hn W
  ∑ i : Fin n, ∫ x,
    (f x - condExp (MeasurableSpace.comap
      (fun x : Fin n → Bool => fun j : {j : Fin n // j ≠ i} => x j) ⊤) μ f x) ^ 2 ∂μ

/-- For every `0 < β < 1`, there is one constant `C > 0`, depending only on `β`, such that
with disorder probability tending to one every real observable satisfies
`Varπ(f) ≤ C ∑ᵢ Eπ[(f - Eπ[f | Xⱼ, j ≠ i])²]`. With disorder probability tending to one,
the discrete heat-bath gap is at least `1 / (C n)` with the same constant.

The disorder is the image of `gaussianSKHeatBath`'s independent centered variance-`1/n`
couplings under multiplication by `β`. By `gaussianSKHeatBath_disorder_map_mul`, these
are independent centered couplings of variance `β²/n`; the realized Gibbs model uses
inverse temperature `1`. The energy uses native conditional expectations and sums over
sites. `gaussianSKHeatBath_discreteGap_eq` identifies the discrete gap with the infimum,
over observables of strictly positive variance, of the average over sites of the
Gibbs-expected site conditional variances divided by `Varπ(f)`. Sizes are indexed by
`n + 1`, covering all positive sizes and the same limit at infinity.

Source: OpenAI, *A spectral gap throughout the high-temperature Sherrington–Kirkpatrick
phase*, and the accompanying formal statement and model:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L11-L72
Scope: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/227.md -/
public theorem_wanted gaussianSKHeatBath_highTemperature (β : ℝ)
    (hβ_pos : 0 < β) (hβ_lt_one : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ =>
        ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).disorderLaw.map
          (fun J => β • J)) {W | ∀ f : (Fin (n + 1) → Bool) → ℝ,
            FiniteProbability.variance
              ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).gibbs W) f ≤
                C * skHeatBathEnergy (n + 1) (Nat.succ_pos n) W f})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
        ((gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).disorderLaw.map
          (fun J => β • J)) {W |
            1 / (C * (n + 1 : ℕ)) ≤
              (gaussianSKHeatBath (n + 1) (Nat.succ_pos n) 1).discreteGap W})
        atTop (𝓝 1)

end WantedExt.StatisticalMechanics
