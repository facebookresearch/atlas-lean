/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.Basic

/-!
# Subword histories: scattered counts with sums and products

A subword history over an alphabet is a formal expression built from words
(monomials) by negation, sum and product. Its value in a word replaces each
word `u` by the number of occurrences of `u` as a scattered subword and
evaluates the arithmetic over the integers.

The scattered count `scatteredCount` below counts index sequences
`1 ≤ i₁ < ⋯ < iₖ ≤ n` with `w_{iⱼ} = uⱼ`, with `|w|_λ = 1` for the empty
word; for example `|aab|_{ab} = 2`. `SubwordHistory` is the expression type
and `eval` its integer value in a word. `scalarMul` (`c(SH)`) and `powSH`
(`∏^e SH`, with `∏^0 SH = λ`) are again histories; Proposition 1 of the
source, stated here as `extended_subwordHistory_eval`, gives their values
`c·|w|_SH` and `|w|_SH ^ e`. `Equivalent` is agreement of values on every
word (for instance, for distinct letters `a ≠ b`, `a × b` and `ab + ba`
are equivalent), and `IsLetterRestricted` says every monomial is a single
letter or `λ`.

The source takes the alphabet finite; the constructions below need only
decidable equality, so finiteness is recorded in the docstrings.
-/

@[expose] public section

namespace Cslib.SubwordHistoryWanted

universe u

/-- Number of occurrences of `u` as a scattered subword of `w`: the number
of index sequences `1 ≤ i₁ < ⋯ < iₖ ≤ n` with `w_{iⱼ} = uⱼ` for all `j`,
where `w = w₁ ⋯ wₙ` and `u = u₁ ⋯ uₖ`. By convention the empty word has
count `1` in every word. For example `|aab|_{ab} = 2`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Section 1 (after Mateescu, Salomaa and Yu),
with `|w|_λ = 1` as in arXiv:1108.2758v1. -/
public def scatteredCount {T : Type*} [DecidableEq T] : List T → List T → ℕ
  | _, [] => 1
  | [], _ :: _ => 0
  | b :: w, a :: u =>
      (if a = b then scatteredCount w u else 0) + scatteredCount w (a :: u)

/-- A subword history in `T`: every word is a monomial, and histories are
closed under negation, sum and product.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Definition 1 of arXiv:1108.2758v1 (after
Mateescu, Salomaa and Yu). -/
public inductive SubwordHistory (T : Type u) : Type u where
  | monomial : List T → SubwordHistory T
  | neg : SubwordHistory T → SubwordHistory T
  | add : SubwordHistory T → SubwordHistory T → SubwordHistory T
  | mul : SubwordHistory T → SubwordHistory T → SubwordHistory T

/-- Value `|w|_SH` of a subword history in a word: a monomial `u` evaluates
to the scattered count `|w|_u`, and `-(SH₁)`, `(SH₁) + (SH₂)`,
`(SH₁) × (SH₂)` evaluate to `-α₁`, `α₁ + α₂`, `α₁ * α₂`. The value is an
integer.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Definition 1 of arXiv:1108.2758v1 (after
Mateescu, Salomaa and Yu). -/
public def eval {T : Type*} [DecidableEq T] :
    SubwordHistory T → List T → ℤ
  | .monomial u, w => (scatteredCount w u : ℤ)
  | .neg SH, w => -(eval SH w)
  | .add SH₁ SH₂, w => eval SH₁ w + eval SH₂ w
  | .mul SH₁ SH₂, w => eval SH₁ w * eval SH₂ w

/-- Canonical zero history `λ + (-λ)`, of value `0` in every word. Helper
for `scalarMul`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Proposition 1 of arXiv:1108.2758v1. -/
public def zeroSH {T : Type*} : SubwordHistory T :=
  .add (.monomial []) (.neg (.monomial []))

/-- Natural multiple of a history by repeated addition, of value `n * α`.
Helper for `scalarMul`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Proposition 1 of arXiv:1108.2758v1. -/
public def natMul {T : Type*} : ℕ → SubwordHistory T → SubwordHistory T
  | 0, _ => zeroSH
  | n + 1, SH => .add SH (natMul n SH)

/-- Scalar multiple `c(SH)` of a history by an integer, again a history.
Its value is `c * |w|_SH` (`extended_subwordHistory_eval`).
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Proposition 1 of arXiv:1108.2758v1. -/
public def scalarMul {T : Type*} (c : ℤ) (SH : SubwordHistory T) :
    SubwordHistory T :=
  if c ≥ 0 then natMul c.toNat SH else .neg (natMul c.natAbs SH)

/-- Power `∏^e SH`: the `e`-fold product of a history with itself, with
`∏^0 SH = λ`, again a history. Its value is `|w|_SH ^ e`
(`extended_subwordHistory_eval`).
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Proposition 1 of arXiv:1108.2758v1. -/
public def powSH {T : Type*} (SH : SubwordHistory T) : ℕ → SubwordHistory T
  | 0 => .monomial []
  | e + 1 => .mul SH (powSH SH e)

/-- Two subword histories are equivalent if they take the same value in
every word of `T*`. For instance, for distinct letters `a ≠ b`, `a × b`
and `ab + ba` are equivalent.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Section 1 of arXiv:1108.2758v1 (after
Mateescu, Salomaa and Yu). -/
public def Equivalent {T : Type*} [DecidableEq T]
    (SH₁ SH₂ : SubwordHistory T) : Prop :=
  ∀ w : List T, eval SH₁ w = eval SH₂ w

/-- A subword history is letter-restricted if each of its monomials is a
single letter of `T` or `λ`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Section 2 of arXiv:1108.2758v1. -/
public def IsLetterRestricted {T : Type*} : SubwordHistory T → Prop
  | .monomial u => u = [] ∨ ∃ a, u = [a]
  | .neg SH => IsLetterRestricted SH
  | .add SH₁ SH₂ => IsLetterRestricted SH₁ ∧ IsLetterRestricted SH₂
  | .mul SH₁ SH₂ => IsLetterRestricted SH₁ ∧ IsLetterRestricted SH₂

/-- Scalar multiples and powers of subword histories evaluate as
expected: for a history `SH` with value `α` in `w`, an integer `c` and
`e ≥ 0`, `c(SH)` has value `c * α` and `∏^e SH` has value `α ^ e`.
Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012,
doi:10.1016/j.tcs.2011.10.017, Proposition 1 of arXiv:1108.2758v1. -/
public theorem_wanted extended_subwordHistory_eval {T : Type*} [DecidableEq T]
    (SH : SubwordHistory T) (c : ℤ) (e : ℕ) (w : List T) :
    eval (scalarMul c SH) w = c * eval SH w ∧
      eval (powSH SH e) w = (eval SH w) ^ e

end Cslib.SubwordHistoryWanted
