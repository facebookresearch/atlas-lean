/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.Basic
public import MathlibExt.TheoryOfComputation.SubwordHistory

/-!
# Subword histories: scattered counts with sums and products

A subword history over an alphabet is a formal expression built from words
(monomials) by negation, sum and product. Its value in a word replaces each
word `u` by the number of occurrences of `u` as a scattered subword and
evaluates the arithmetic over the integers.

The scattered count `scatteredCount`, defined in
`MathlibExt.TheoryOfComputation.SubwordHistory`, counts index sequences
`1 ≤ i₁ < ⋯ < iₖ ≤ n` with `w_{iⱼ} = uⱼ`, with `|w|_λ = 1` for the empty
word; for example `|aab|_{ab} = 2`. `SubwordHistory` is the expression type
and `eval` its integer value in a word. `scalarMul` (`c(SH)`) and `powSH`
(`∏^e SH`, with `∏^0 SH = λ`) are again histories; Proposition 1 of the
source, proved in `MathlibExt.TheoryOfComputation.SubwordHistory` as
`extended_subwordHistory_eval`, gives their values
`c·|w|_SH` and `|w|_SH ^ e`. `Equivalent` is agreement of values on every
word (for instance, for distinct letters `a ≠ b`, `a × b` and `ab + ba`
are equivalent), and `IsLetterRestricted` says every monomial is a single
letter or `λ`.

The source works over an alphabet, finite by the usual convention. The
definitions below work over any type `T` of letters, finite or not (the counts
and values need decidable equality), so no finiteness hypothesis appears.
-/

@[expose] public section

namespace Cslib.SubwordHistoryWanted

universe u

-- The zero history `λ + (-λ)`, used by `scalarMul` for `c = 0`.

-- The `n`-fold sum `SH + (SH + ⋯ + zeroSH)`, used by `scalarMul`.

/-- **Equivalent subword histories.** Two subword histories are equivalent if
they take the same value in every word of `T*`. For instance, for distinct
letters `a ≠ b`, `a × b` and `ab + ba` are equivalent.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012, doi:10.1016/j.tcs.2011.10.017,
Section 1 of arXiv:1108.2758v1 (after Mateescu, Salomaa and Yu). -/
public def Equivalent {T : Type*} [DecidableEq T]
    (SH₁ SH₂ : SubwordHistory T) : Prop :=
  ∀ w : List T, eval SH₁ w = eval SH₂ w

/-- **Letter-restricted subword histories.** A subword history is
letter-restricted if each of its monomials is a single letter of `T` or `λ`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012, doi:10.1016/j.tcs.2011.10.017,
Section 2 of arXiv:1108.2758v1. -/
public def IsLetterRestricted {T : Type*} : SubwordHistory T → Prop
  | .monomial u => u = [] ∨ ∃ a, u = [a]
  | .neg SH => IsLetterRestricted SH
  | .add SH₁ SH₂ => IsLetterRestricted SH₁ ∧ IsLetterRestricted SH₂
  | .mul SH₁ SH₂ => IsLetterRestricted SH₁ ∧ IsLetterRestricted SH₂

end Cslib.SubwordHistoryWanted
