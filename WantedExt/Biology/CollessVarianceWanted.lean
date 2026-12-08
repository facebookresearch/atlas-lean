/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.YuleSecondMomentWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Variance of the Colless index under the Yule model -/

@[expose] public section

namespace WantedExt.Biology.CollessVarianceWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.YuleSecondMomentWanted
open Filter Asymptotics
open scoped BigOperators

/-- The existing Colless index, cast to a real-valued tree index. -/
noncomputable def collessIndexReal : TreeIndex :=
  fun _ t => (t.collessIndex : ℝ)

/-- Variance under the concrete Yule weights on leaf labels `{1, …, n}`.
The unused zero-leaf value is zero, following `yuleMoment`. -/
noncomputable def collessVariance (n : ℕ) : ℝ :=
  yuleMoment collessIndexReal 2 n - (yuleMoment collessIndexReal 1 n) ^ 2

/-- The second-order harmonic sum `H_n^(2) = ∑_{k=1}^n 1/k²`, with `H_0^(2) = 0`. -/
noncomputable def harmonicTwo (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2

/-- The exact variance expression, with floors computed in naturals before casting to reals. -/
noncomputable def collessVarianceFormula (n : ℕ) : ℝ :=
  let x := (n : ℝ)
  let a := ((n / 2 : ℕ) : ℝ)
  let b := (((n + 2) / 4 : ℕ) : ℝ)
  (5 * x ^ 2 + 7 * x) / 2 + (6 * x + 1) * a - 4 * a ^ 2 + 8 * b ^ 2 -
    8 * (x + 1) * b - 6 * x * (harmonic n : ℝ) +
    (2 * a - x * (x - 3)) * (harmonic (n / 2) : ℝ) -
    x ^ 2 * harmonicTwo (n / 2) +
    (x ^ 2 + 3 * x - 2 * a) * (harmonic ((n + 2) / 4) : ℝ) -
    2 * x * (harmonic (n / 4) : ℝ)

/-- The asymptotic expression through the linear term, with `m = ⌊n/4⌋`.
The logarithmic term is `-2n log m`, including the residue-dependent logarithm. -/
noncomputable def collessVarianceExpansion (n : ℕ) : ℝ :=
  let m := ((n / 4 : ℕ) : ℝ)
  (-8 / 3 : ℝ) * (Real.pi ^ 2 + Real.log 64 - 18) * m ^ 2 -
    2 * (n : ℝ) * Real.log m +
    (20 - 8 * Real.eulerMascheroniConstant - 32 * Real.log 2 +
      (24 - (4 / 3 : ℝ) * Real.pi ^ 2 - 8 * Real.log 2) * ((n % 4 : ℕ) : ℝ)) * m

/-- For every `n ≥ 1`, the variance of the Colless index of an unordered, distinctly
leaf-labeled rooted binary phylogenetic tree under the Yule model equals
`collessVarianceFormula n`. The tree space and statistic are the existing rooted-tree quotient
and Colless index; the law and moments are the concrete `yuleLaw` and `yuleMoment`.
Here `H_n` is Mathlib's `harmonic n` cast to `ℝ`, with `H_0 = 0`.

As `n → ∞` through naturals, subtracting `collessVarianceExpansion n` leaves a bounded
remainder. In particular the variance is asymptotic to `(3 - π²/6 - log 2)n²`, and its square
root is asymptotic to `√(3 - π²/6 - log 2)n`, expressing linear standard-deviation growth.
Real logarithms use Mathlib's total convention; their values at small `n` do not affect these
`atTop` claims. No unproved second-moment recursion is assumed.

Source: Gabriel Cardona, Arnau Mir and Francesc Rosselló, "Exact formulas for the variance of
several balance indices under the Yule model" (2012), Theorem 4, Corollaries 7–8 and the proof
of Corollary 8, https://doi.org/10.48550/arXiv.1202.6573.
The expansion corrects Corollary 8's printed `-8m log m`: for `n = 4m + r`, its proof also
contains `-2r log m`, giving `-2n log m` and the displayed residue coefficient. -/
public theorem_wanted colless_variance_yule :
    (∀ (n : ℕ) (_hn : 1 ≤ n), collessVariance n = collessVarianceFormula n) ∧
    ((fun n : ℕ => collessVariance n - collessVarianceExpansion n)
      =O[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
    ((fun n : ℕ => collessVariance n)
      ~[atTop] (fun n : ℕ => (3 - Real.pi ^ 2 / 6 - Real.log 2) * (n : ℝ) ^ 2)) ∧
    ((fun n : ℕ => Real.sqrt (collessVariance n))
      ~[atTop] (fun n : ℕ => Real.sqrt (3 - Real.pi ^ 2 / 6 - Real.log 2) * (n : ℝ)))

end WantedExt.Biology.CollessVarianceWanted
