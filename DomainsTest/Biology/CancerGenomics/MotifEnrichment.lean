/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MotifEnrichment
import Mathlib.Tactic.NormNum

/-! Tests for the motif-context enrichment of mutations and the minimal attributable count:
concrete counts with enrichment above, below and equal to `1`, the clauses of the spec on the
first (non-vacuity), and counterexamples showing that the excess formula needs `Con_C > 0` and
`Mut_TCA > 0`. -/

namespace DomainsTest.Biology.CancerGenomics.MotifEnrichment

open Domains.Biology.CancerGenomics.MotifEnrichment

/-! ### Concrete counts -/

/-- `10` motif mutations among `40` cytosine mutations, with `5` motifs among `100` cytosines,
have `Min_TCA = 8`, from `E_TCA = 10 · 100 / (40 · 5) = 5` and `Min_TCA = 10 · 4 / 5`. -/
example : minAttributableCount 10 40 5 100 = 8 := by
  norm_num [minAttributableCount]

/-- The same value from the spec: `Min_TCA = 10 - 40 · 5 / 100 = 8`, with `E_TCA = 5 > 1`, so
`Min_TCA` is positive and at most `Mut_TCA = 10` (non-vacuity). -/
example : (5 : ℝ) = (10 / 5) / (40 / 100) ∧ minAttributableCount 10 40 5 100 = 10 - 40 * 5 / 100 ∧
    0 < minAttributableCount 10 40 5 100 ∧ minAttributableCount 10 40 5 100 ≤ 10 := by
  have h := minAttributableCount_spec (mutMotif := 10) (mutC := 40) (conMotif := 5)
    (conC := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (E := 5) (by norm_num)
  refine ⟨by norm_num, by exact_mod_cast h.2.2.1, h.2.2.2.1.2 (by norm_num), ?_⟩
  exact_mod_cast h.2.2.2.2

/-- An enrichment below `1` (`E_TCA = 1 · 100 / (40 · 5) = 1 / 2`) gives a negative minimal
count, `Min_TCA = 1 - 2 = -1`. -/
example : minAttributableCount 1 40 5 100 = -1 := by
  norm_num [minAttributableCount]

/-- An enrichment of exactly `1` (`E_TCA = 2 · 100 / (40 · 5)`) gives `Min_TCA = 0`: the motif
receives exactly its proportional share of the cytosine mutations. -/
example : minAttributableCount 2 40 5 100 = 0 := by
  norm_num [minAttributableCount]

/-! ### Why the counts must be positive -/

/-- With `Con_C = 0`, `E_TCA = 0` and Lean's `x / 0 = 0` give `Min_TCA = 0`, while
`Mut_TCA - Mut_C Con_TCA / Con_C = 10`: the excess formula needs `Con_C > 0`. -/
example : minAttributableCount 10 40 5 0 = 0 ∧ ((10 : ℕ) : ℝ) - 40 * 5 / (0 : ℕ) = 10 := by
  norm_num [minAttributableCount]

/-- With `Mut_TCA = 0` and the other counts of the first example, `Min_TCA = 0`, while
`Mut_TCA - Mut_C Con_TCA / Con_C = -2`: the excess formula needs `Mut_TCA > 0`. -/
example : minAttributableCount 0 40 5 100 = 0 ∧ ((0 : ℕ) : ℝ) - 40 * 5 / (100 : ℕ) = -2 := by
  norm_num [minAttributableCount]

end DomainsTest.Biology.CancerGenomics.MotifEnrichment
