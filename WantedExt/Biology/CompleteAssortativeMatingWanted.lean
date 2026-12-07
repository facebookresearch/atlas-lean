/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Logic.Function.Iterate

/-! # Complete assortative mating without dominance and with equal fertility -/

@[expose] public section

namespace WantedExt.Biology.CompleteAssortativeMatingWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit iidGenotype)

/-- Initial weights of `AA`, `Aa`, and `aa`, with `true` denoting `A`. The weight of the
unordered heterozygote is split equally between its two ordered representations. -/
noncomputable def initialWeights (r s t : ℝ) (g : Bool × Bool) : ℝ :=
  if g.1 = g.2 then cond g.1 r t else s / 2

/-- Complete assortative mating: each genotype group contributes its parental weight times
its offspring law, obtained from independent Mendelian transmissions by two parents of that
same genotype. The two heterozygote orientations have the same transmission law. Equal
fertility is represented by a common reproduction factor of one. -/
noncomputable def assortativeStep (w : (Bool × Bool) → ℝ) (g : Bool × Bool) : ℝ :=
  ∑ parent : Bool × Bool, w parent * (iidGenotype (transmit parent) g).toReal

/-- Generation `G₁` is initial; `Gₙ` follows `n - 1` reproduction steps. -/
noncomputable def generation (r s t : ℝ) (n : ℕ) : (Bool × Bool) → ℝ :=
  assortativeStep^[n - 1] (initialWeights r s t)

/-- The weights of the unordered genotypes `AA`, `Aa`, and `aa`, in that order. -/
def genotypeWeights (w : (Bool × Bool) → ℝ) : ℝ × ℝ × ℝ :=
  (w (true, true), w (true, false) + w (false, true), w (false, false))

/-- Under complete assortative mating by genotype, without dominance and with equal fertility,
an initial population with nonnegative weights `r`, `s`, and `t` for `AA`, `Aa`, and `aa`
has the displayed genotype weights in `G₂` and every `Gₙ` for `n ≥ 2`.

The model uses the Mendelian law `transmit` and independent transmissions within each mating.
Weights factor out the common positive reproduction multiplier: actual population numbers are
proportional to these weights. No positive-total assumption is needed, so the empty population
`r = s = t = 0` is included. When `r + s + t > 0`, dividing each displayed weight by
`r + s + t` gives genotype frequencies. Real weights are finite.

Source: E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian
population", Genetics 1 (1916), 608–616, "Assortative mating in the absence of dominance",
pp. 611–612, especially general term (4), https://doi.org/10.1093/genetics/1.6.608. -/
public theorem_wanted genotype_proportions (r s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    genotypeWeights (generation r s t 2) =
      ((4 * r + s) / 4, 2 * s / 4, (s + 4 * t) / 4) ∧
    ∀ n : ℕ, 2 ≤ n →
      genotypeWeights (generation r s t n) =
        (((2 : ℝ) ^ n * r + ((2 : ℝ) ^ (n - 1) - 1) * s) / (2 : ℝ) ^ n,
          2 * s / (2 : ℝ) ^ n,
          (((2 : ℝ) ^ (n - 1) - 1) * s + (2 : ℝ) ^ n * t) / (2 : ℝ) ^ n)

end WantedExt.Biology.CompleteAssortativeMatingWanted
