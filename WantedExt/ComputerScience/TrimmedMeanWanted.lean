/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sort

/-!
# Sub-Gaussian and contamination-robust univariate trimmed mean

Lugosi and Mendelson's sample-splitting trimmed mean of a real random variable `X` with finite
variance, from `2N` observations of which an adversary may change at most `η (2N)`: the first half
fixes the truncation levels by empirical quantiles, and the second half is averaged after
truncation.

* `orderStat`, `clip`, `trimLevel` and `trimmedMean` give the estimator.
* `centeredQuantile` and `tailExpectation` give the quantiles `Q_p(X̄)` of `X̄ = X - μ` and the
  one-sided tail expectation `𝓔(p, X)`.
* `trimmedMean_deviation` states Theorem 1 (first assertion) and the bound (2.6).

Source: G. Lugosi and S. Mendelson, "Robust multivariate mean estimation: the optimality of trimmed
mean", The Annals of Statistics 49(1) (2021), 393–410, doi:10.1214/20-AOS1961; read as
arXiv:1907.11391: Section 2, (2.1), the definition of `𝓔` before (2.3), the univariate mean
estimator, Theorem 1 and (2.4)–(2.6).
-/

@[expose] public section

namespace WantedExt.ComputerScience.TrimmedMeanWanted

open MeasureTheory ProbabilityTheory

/-- **The `k`-th smallest entry** (counted from `1`) of a finite sequence `y`, that is, entry
`k - 1` of its non-decreasing rearrangement `y*_1 ≤ ⋯ ≤ y*_N`; it is `0` when `k` is `0` or more
than `N`. -/
noncomputable def orderStat {N : ℕ} (y : Fin N → ℝ) (k : ℕ) : ℝ :=
  ((List.ofFn y).insertionSort (· ≤ ·)).getD (k - 1) 0

/-- **Truncation** `φ_{a,b}(x) = min (max x a) b` to the interval `[a, b]`. -/
noncomputable def clip (a b x : ℝ) : ℝ := min (max x a) b

/-- **The trimming level** `ε = 8η + 12 log(4/δ)/N` for contamination level `η` and confidence
`δ`. -/
noncomputable def trimLevel (N : ℕ) (η δ : ℝ) : ℝ := 8 * η + 12 * Real.log (4 / δ) / N

/-- **The univariate trimmed mean** of Lugosi and Mendelson. From the corrupted first half `y`,
take as truncation levels the `⌈εN⌉`-th smallest entry `α` and the `⌈εN⌉`-th largest entry `β`
(the `(N + 1 - ⌈εN⌉)`-th smallest), trimming `⌈εN⌉ - 1` entries from each tail, and return the
average `(1/N) Σ_i φ_{α,β}(x_i)` over the corrupted second half `x`.

The source takes `α = y*_{εN}` and `β = y*_{(1-ε)N}`, which needs `εN` to be an integer; the
rounding here is one for which its proof goes through as written. -/
noncomputable def trimmedMean {N : ℕ} (ε : ℝ) (x y : Fin N → ℝ) : ℝ :=
  (∑ i, clip (orderStat y ⌈ε * N⌉₊) (orderStat y (N + 1 - ⌈ε * N⌉₊)) (x i)) / N

/-- **The quantile** `Q_p(X̄) = sup {M : P(X̄ ≥ M) ≥ 1 - p}` of the centred variable
`X̄ = X - E X` when `X` has law `μ` (Lugosi and Mendelson, (2.1)). -/
noncomputable def centeredQuantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sSup {M : ℝ | 1 - p ≤ (μ {x | M ≤ x - ∫ y, y ∂μ}).toReal}

/-- **The one-sided tail expectation** `𝓔(p, X) = max (E[|X̄| 1{X̄ ≤ Q_{p/2}(X̄)}],
E[|X̄| 1{X̄ ≥ Q_{1-p/2}(X̄)}])` of the centred variable `X̄ = X - E X` when `X` has law `μ`
(Lugosi and Mendelson, the definition before (2.3)). -/
noncomputable def tailExpectation (μ : Measure ℝ) (p : ℝ) : ℝ :=
  max (∫ x, Set.indicator {x | x - ∫ y, y ∂μ ≤ centeredQuantile μ (p / 2)}
      (fun x => |x - ∫ y, y ∂μ|) x ∂μ)
    (∫ x, Set.indicator {x | centeredQuantile μ (1 - p / 2) ≤ x - ∫ y, y ∂μ}
      (fun x => |x - ∫ y, y ∂μ|) x ∂μ)

/-- **Sub-Gaussian and contamination-robust univariate trimmed mean** (Lugosi and Mendelson 2021,
Theorem 1, first assertion, and (2.6)). Let `X` be a real random variable with law `μ`, finite
variance `σ_X²` and mean `μ_X`, whose law is absolutely continuous, the standing assumption of the
source's Section 2.

1. Let `N ≥ 1` and let `X_1, …, X_N, Y_1, …, Y_N` be independent with law `μ`. Let `η ≥ 0`,
   `e^{-N/4} ≤ δ < 1`, and suppose `ε = 8η + 12 log(4/δ)/N < 1/4`. Then there is an event `G` of
   probability at least `1 - δ` such that, for every outcome in `G` and every corruption
   `x̃, ỹ` of the sample that changes at most `η (2N)` of its `2N` observations, the trimmed mean
   satisfies `|μ̂ - μ_X| ≤ 3 𝓔(4ε, X) + 2 σ_X √(log(4/δ)/N)`. The event depends only on the
   uncorrupted sample, so the bound holds whichever corruption the adversary chooses after seeing
   it.
2. `𝓔(p, X) ≤ σ_X √(8p)` for `0 < p < 1`.

Without absolute continuity the second part fails: for `X̄ = ±1` with probability `1/2` each,
`𝓔(p, X) = 1/2 > √(8p) = σ_X √(8p)` for `p < 1/32`.

Source: G. Lugosi and S. Mendelson, The Annals of Statistics 49(1) (2021), 393–410, Section 2,
Theorem 1 and (2.4)–(2.6). -/
theorem_wanted trimmedMean_deviation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x ^ 2) μ) (hac : μ ≪ volume) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
      (X Y : Fin N → Ω → ℝ), 1 ≤ N → (∀ i, Measurable (X i) ∧ Measurable (Y i)) →
      iIndepFun (Sum.elim X Y) P → (∀ i, P.map (X i) = μ ∧ P.map (Y i) = μ) →
      ∀ η δ : ℝ, 0 ≤ η → Real.exp (-(N : ℝ) / 4) ≤ δ → δ < 1 → trimLevel N η δ < 1 / 4 →
      ∃ G : Set Ω, MeasurableSet G ∧ ENNReal.ofReal (1 - δ) ≤ P G ∧
        ∀ ω ∈ G, ∀ xt yt : Fin N → ℝ,
          (((Finset.univ.filter fun i => xt i ≠ X i ω).card +
            (Finset.univ.filter fun i => yt i ≠ Y i ω).card : ℕ) : ℝ) ≤ η * (2 * N) →
          |trimmedMean (trimLevel N η δ) xt yt - ∫ x, x ∂μ| ≤
            3 * tailExpectation μ (4 * trimLevel N η δ) +
              2 * Real.sqrt (∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ) * Real.sqrt (Real.log (4 / δ) / N)) ∧
    ∀ p : ℝ, 0 < p → p < 1 →
      tailExpectation μ p ≤ Real.sqrt (∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ) * Real.sqrt (8 * p)

end WantedExt.ComputerScience.TrimmedMeanWanted
