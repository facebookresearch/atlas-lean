/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Nullisomy and monosomy probabilities in multipolar divisions

Per-chromosome nullisomy and monosomy probabilities for one daughter cell of a
`k`-ploid mother dividing with `p` spindle poles, the binomial laws of the
genome-wide counts, and the at-least-one probabilities.
-/

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Biology.MultipolarNullisomyMonosomyWanted

/-- The unordered distinct pole pairs among `p` poles, as two-element subsets of
`Fin p`. Each replicated chromosome sends its two sister chromatids to the two poles
of one such pair. -/
public def polePairChoices (p : ℕ) : Finset (Finset (Fin p)) :=
  Finset.univ.filter (fun s : Finset (Fin p) => s.card = 2)

/-- The number of copies of chromosome `c` received by daughter cell `d`: the number
of the `k` chromatid pairs of that chromosome whose pole pair contains `d`. The
daughter is nullisomic for `c` when this is `0` and monosomic when it is `1`. -/
public def daughterCopies {Ω : Type*} {p k M : ℕ}
    (Y : Fin M → Fin k → Ω → Finset (Fin p)) (d : Fin p) (c : Fin M) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => d ∈ Y c i ω)).card

/-- The number of chromosomes for which daughter cell `d` is nullisomic. -/
public def nullisomicCount {Ω : Type*} {p k M : ℕ}
    (Y : Fin M → Fin k → Ω → Finset (Fin p)) (d : Fin p) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun c : Fin M => daughterCopies Y d c ω = 0)).card

/-- The number of chromosomes for which daughter cell `d` is monosomic. -/
public def monosomicCount {Ω : Type*} {p k M : ℕ}
    (Y : Fin M → Fin k → Ω → Finset (Fin p)) (d : Fin p) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun c : Fin M => daughterCopies Y d c ω = 1)).card

/-- The number of chromosomes for which daughter cell `d` is nullisomic or monosomic. -/
public def nullOrMonoCount {Ω : Type*} {p k M : ℕ}
    (Y : Fin M → Fin k → Ω → Finset (Fin p)) (d : Fin p) (ω : Ω) : ℕ :=
  (Finset.univ.filter
    (fun c : Fin M => daughterCopies Y d c ω = 0 ∨ daughterCopies Y d c ω = 1)).card

/-- **Nullisomy and monosomy probabilities in multipolar divisions.** A `k`-ploid mother
cell (`k ≥ 1` copies of each of `M` chromosomes) divides with `p ≥ 2` spindle poles.
Each chromatid pair goes to an unordered pair of distinct poles, uniform among the
`C(p,2)` choices (`hlaw`), independently across pairs (`hindep`). For a fixed daughter
cell `d` and chromosome `c`, with `Y` the pole-pair field:

- `P(nullisomy) = ((p - 2) / p)^k`,
- `P(monosomy) = 2 * k * (p - 2)^(k-1) / p^k`,
- `P(nullisomy or monosomy) = ((p - 2)^k + 2 * k * (p - 2)^(k-1)) / p^k`.

The genome-wide counts are binomial with the corresponding per-chromosome probability,
so `P(at least one nullisomy) = 1 - (1 - ((p - 2) / p)^k)^M`, and analogously for
monosomy and for nullisomy-or-monosomy.

The measurability hypothesis `hmeas` is the standard regularity condition. Bipolar
divisions (`p = 2`: nullisomy impossible for `k ≥ 1`, monosomy impossible for `k ≥ 2`
and certain for `k = 1`) and the tetraploid (`k = 4`, `M = 23`) instances
(`1/81` for `p = 3`, `1/16` for `p = 4`) are exact instances of these formulas.

Source: N. C. Baudoin, J. M. Nicholson, K. Soto, O. Martin, J. Chen and D. Cimini,
"Asymmetric clustering of centrosomes defines the early evolution of tetraploid cells",
eLife 9 (2020) e54565, Materials and Methods ("Probabilistic model for karyotypic
outcomes of multipolar divisions", Equations 1–11),
https://doi.org/10.7554/elife.54565, PMCID PMC7250578. -/
public theorem_wanted multipolar_nullisomy_monosomy (p k M : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin M → Fin k → Ω → Finset (Fin p))
    (hmeas : ∀ c i, Measurable (Y c i))
    (hindep : iIndepFun (fun x : Fin M × Fin k => Y x.1 x.2) P)
    (hlaw : ∀ c i, HasLaw (Y c i) (Measure.uniformOfFinset (polePairChoices p)) P)
    (d : Fin p) (c : Fin M)
    (qNull qMono qUnion : unitInterval)
    (hqNull : (qNull : ℝ) = (((p : ℝ) - 2) / (p : ℝ)) ^ k)
    (hqMono : (qMono : ℝ) =
      2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1) / (p : ℝ) ^ k)
    (hqUnion : (qUnion : ℝ) =
      (((p : ℝ) - 2) ^ k + 2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1)) / (p : ℝ) ^ k) :
    P.real {ω | daughterCopies Y d c ω = 0} = (((p : ℝ) - 2) / (p : ℝ)) ^ k ∧
    P.real {ω | daughterCopies Y d c ω = 1} =
      2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1) / (p : ℝ) ^ k ∧
    P.real ({ω | daughterCopies Y d c ω = 0} ∪ {ω | daughterCopies Y d c ω = 1}) =
      (((p : ℝ) - 2) ^ k + 2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1)) / (p : ℝ) ^ k ∧
    HasLaw (nullisomicCount Y d) (ProbabilityTheory.binomial M qNull) P ∧
    HasLaw (monosomicCount Y d) (ProbabilityTheory.binomial M qMono) P ∧
    HasLaw (nullOrMonoCount Y d) (ProbabilityTheory.binomial M qUnion) P ∧
    P.real {ω | 1 ≤ nullisomicCount Y d ω} =
      1 - (1 - (((p : ℝ) - 2) / (p : ℝ)) ^ k) ^ M ∧
    P.real {ω | 1 ≤ monosomicCount Y d ω} =
      1 - (1 - 2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1) / (p : ℝ) ^ k) ^ M ∧
    P.real {ω | 1 ≤ nullOrMonoCount Y d ω} =
      1 - (1 - (((p : ℝ) - 2) ^ k + 2 * (k : ℝ) * ((p : ℝ) - 2) ^ (k - 1)) /
        (p : ℝ) ^ k) ^ M

end WantedExt.Biology.MultipolarNullisomyMonosomyWanted
