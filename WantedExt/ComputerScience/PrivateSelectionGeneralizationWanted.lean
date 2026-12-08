/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Differentially private selection generalizes in expectation: wanted result

The empirical value of a statistic selected by a differentially private algorithm is close to
its population value in expectation, up to `e^ε - 1 + δ`. The definitions are those of
`CSLibExt.Crypto.Privacy.Basic` (`DifferentiallyPrivate`, `hammingAdj`).

* `differentiallyPrivate_selection_generalizes_in_expectation`: generalization in expectation
  for an `(ε, δ)`-differentially private Markov kernel selecting `[0, 1]`-valued queries
  (C. Dwork, V. Feldman, M. Hardt, T. Pitassi, O. Reingold and A. Roth, *Preserving
  Statistical Validity in Adaptive Data Analysis*, STOC 2015, arXiv:1411.2664; R. Bassily,
  K. Nissim, A. Smith, T. Steinke, U. Stemmer and J. Ullman, *Algorithmic Stability for
  Adaptive Data Analysis*, STOC 2016, arXiv:1511.02513).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- **Generalization in expectation of differentially private selection.** Let `P` be a
probability distribution on `𝒳`, let the data set `S` consist of `n > 0` independent samples
from `P`, and let the analyst's algorithm `A`, a Markov kernel from data sets to a space `Q`
of queries `φ q : 𝒳 → [0, 1]`, be `(ε, δ)`-differentially private for data sets differing in
one element, with `0 ≤ ε` and `δ ≠ ⊤`. Then the empirical mean of the selected query is close
to its population mean in expectation, over both `S` and the randomness of `A`:
`|E[(1/n) ∑ i, φ q (S i)] - E[E_P[φ q]]| ≤ e^ε - 1 + δ` (C. Dwork, V. Feldman, M. Hardt,
T. Pitassi, O. Reingold and A. Roth, *Preserving Statistical Validity in Adaptive Data
Analysis*, STOC 2015, arXiv:1411.2664; R. Bassily, K. Nissim, A. Smith, T. Steinke,
U. Stemmer and J. Ullman, *Algorithmic Stability for Adaptive Data Analysis*, STOC 2016,
arXiv:1511.02513). Dwork et al. work over a discrete universe (arXiv:1411.2664v3, §2, with
the bound in §2.1, Corollary 7) and Bassily et al. over a finite universe (arXiv:1511.02513v1,
§1.1, with the bound in §3.1, Lemma 3.1); an arbitrary measurable space `𝒳` is this
formalization's extension. Taking the queries from a measurable space `Q`, with `φ` jointly
measurable, is also this formalization's choice; the sources let the algorithm output any
function from `𝒳` to `[0, 1]`. -/
public theorem_wanted differentiallyPrivate_selection_generalizes_in_expectation
    {𝒳 Q : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Q]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (A : Kernel (Fin n → 𝒳) Q) [IsMarkovKernel A] (φ : Q → 𝒳 → ℝ)
    (hφ : Measurable (Function.uncurry φ)) (hφ01 : ∀ q z, φ q z ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    (hA : DifferentiallyPrivate hammingAdj (fun S ↦ A S) ε δ) :
    |∫ p, ((1 / n : ℝ) * ∑ i, φ p.2 (p.1 i)) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)
      - ∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)|
      ≤ Real.exp ε - 1 + δ.toReal

end Cslib.Crypto.Privacy
