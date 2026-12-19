/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Viability selection in an inbred population

With genotype frequencies of inbreeding coefficient `F` and viabilities `1 + s`, `1 + h s`, `1`,
one round of viability selection changes the frequency of `A` by
`s p q [p + F q + h (1 - F) (1 - 2 p)] / w̄` (`inbredSelection_change`).

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section V.2, equation (V-2), and Section V.14, equation (V-48).
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.Inbreeding

/-- **Viability selection in an inbred population.** At a biallelic locus with frequency `p` of
`A` (`q = 1 - p`), let the genotypes `AA`, `Aa`, `aa` have the frequencies
`p² + F p q`, `2 p q (1 - F)`, `q² + F p q` of inbreeding coefficient `F` and viabilities
`1 + s`, `1 + h s`, `1`, with mean viability `w̄ = 1 + s (p² + F p q) + 2 h s p q (1 - F) ≠ 0`.
The frequency of `A` among the survivors is
`p' = [(p² + F p q) (1 + s) + p q (1 - F) (1 + h s)] / w̄`, and

1. `p' - p = s p q [p + F q + h (1 - F) (1 - 2 p)] / w̄`;
2. for `F = 0` this is the random-mating change `s p q [h + p (1 - 2 h)] / w̄`;
3. for `F = 1` it is `s p q / w̄`, the haploid change for relative fitness `1 + s`.

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section V.2, equation (V-2) (the genotype frequencies), and Section V.14, equation (V-48). -/
public theorem inbredSelection_change (p F s h : ℝ)
    (hw : 1 + s * (p ^ 2 + F * p * (1 - p)) + 2 * h * s * p * (1 - p) * (1 - F) ≠ 0) :
    let q := 1 - p
    let w := 1 + s * (p ^ 2 + F * p * q) + 2 * h * s * p * q * (1 - F)
    let p' := ((p ^ 2 + F * p * q) * (1 + s) + p * q * (1 - F) * (1 + h * s)) / w
    p' - p = s * p * q * (p + F * q + h * (1 - F) * (1 - 2 * p)) / w ∧
      (F = 0 → p' - p = s * p * q * (h + p * (1 - 2 * h)) / w) ∧
      (F = 1 → p' - p = s * p * q / w) := by
  intro q w p'
  have hw' : w ≠ 0 := hw
  have h1 : p' - p = s * p * q * (p + F * q + h * (1 - F) * (1 - 2 * p)) / w := by
    simp only [p']
    rw [eq_div_iff hw', sub_mul, div_mul_cancel₀ _ hw']
    simp only [w, q]
    ring
  refine ⟨h1, fun hF => ?_, fun hF => ?_⟩
  · rw [h1, hF]
    ring
  · rw [h1, hF]
    simp only [q]
    ring

end MathlibExt.Biology.PopulationGenetics.Inbreeding
