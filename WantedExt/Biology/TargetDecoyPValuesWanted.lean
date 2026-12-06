/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Target–decoy p-values for peptide–spectrum matches

The real-valued scores `T g` and `D g` represent the maximum peptide scores
for spectrum `g` over the target and decoy databases, respectively.
`H g = false` means that the generating peptide is absent from the target
database. These maxima are taken as given, without modeling the databases.
-/

@[expose] public section

namespace WantedExt.Biology.TargetDecoyPValuesWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Asymptotics

/-- The empirical target–decoy p-value from the first `q` spectra, indexed
by `Finset.range q`. It counts decoy maxima at least as large as the target
maximum, adds one, and divides by `q + 1`. When `g < q`, the sum includes
the decoy from spectrum `g` itself. -/
noncomputable def targetDecoyPValue {Ω : Type*} (T D : ℕ → Ω → ℝ)
    (q g : ℕ) (ω : Ω) : ℝ :=
  (1 + ∑ h ∈ Finset.range q, if T g ω ≤ D h ω then (1 : ℝ) else 0) /
    ((q : ℝ) + 1)

/-- The supremum, over thresholds in `[0,1]`, of the absolute difference
between the conditional CDF of `targetDecoyPValue T D q g` given absence
from the target database and the uniform CDF. Its probability interpretation
requires a probability measure and a measurable null event of positive measure. -/
noncomputable def targetDecoyUniformityError {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T D : ℕ → Ω → ℝ) (H : ℕ → Ω → Bool) (q g : ℕ) : ℝ :=
  ⨆ u : Set.Icc (0 : ℝ) 1,
    |(cond μ {ω | H g ω = false}).real
      {ω | targetDecoyPValue T D q g ω ≤ (u : ℝ)} - (u : ℝ)|

/-- **Asymptotic null uniformity of target–decoy p-values.** Suppose the
measurable triples `(T g, D g, H g)` are independent and identically
distributed, the unconditional decoy law equals the target law conditional
on `H g = false`, and their common score distribution has a continuous CDF.
Then, for every fixed spectrum `g`, the supremum conditional-CDF error of
`targetDecoyPValue T D q g` over `[0,1]` is `O(q⁻¹)` as `q` tends to infinity.
An infinite i.i.d. sequence represents growing samples; eventually `g < q`.
The implicit constant is independent of `q`. Positive null probability and
measurability make the conditional probabilities well-defined.

No independence between coordinates of one triple is assumed. The comparison
is `D h ≥ T g`, including the same-spectrum decoy; the source prints the
opposite comparison in Proposition 3.1.

The null describes database incompleteness, not correctness of the highest
scoring target match. The source's application of Storey's method concerns
database-incompleteness local false discovery rates; this statement gives no
control of score-ordering errors when the generator is in the target database.

Source: Chris McKennan, Zhe Sang and Yi Shi, "A novel framework to quantify
uncertainty in peptide-tandem mass spectrum matches with application to
nanobody peptide identification", Annals of Applied Statistics 19 (2025),
614–636, https://doi.org/10.1214/24-aoas1975. Numbering follows
arXiv:2110.07818v1, Section 3, Section 3.1 (Proposition 3.1), and Section 3.2. -/
theorem_wanted target_decoy_pvalues_asymptotically_uniform
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T D : ℕ → Ω → ℝ) (H : ℕ → Ω → Bool)
    (hmeas : ∀ g, Measurable (fun ω => (T g ω, D g ω, H g ω)))
    (hindep : iIndepFun (fun g ω => (T g ω, D g ω, H g ω)) μ)
    (hident : ∀ g, IdentDistrib (fun ω => (T g ω, D g ω, H g ω))
      (fun ω => (T 0 ω, D 0 ω, H 0 ω)) μ μ)
    (hnull : ∀ g, 0 < μ {ω | H g ω = false})
    (hscore : ∀ g, IdentDistrib (D g) (T g) μ (cond μ {ω | H g ω = false}))
    (hcontinuous : Continuous (cdf (μ.map (D 0)))) (g : ℕ) :
    (fun q : ℕ => targetDecoyUniformityError μ T D H q g) =O[atTop]
      (fun q : ℕ => (q : ℝ)⁻¹)

end WantedExt.Biology.TargetDecoyPValuesWanted
