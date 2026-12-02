/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Leftmost-longest replaceAll
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RegularExpressions

@[expose] public section

namespace Cslib.ReplaceAllWanted

/-!
# Leftmost-longest replaceAll

The `replaceAll` function with a regular-expression pattern scans a subject string left to
right and replaces each leftmost and longest match of the pattern by a replacement string; a
pattern denoting only the empty word inserts the replacement between letters and at both
ends.

Let `Σ` be a finite alphabet and `e` a regular expression over `Σ`. The language `L(e)` is
`e.matches'`, Mathlib's `RegularExpression.matches'`, whose defining clauses are the page's
inductive clauses for `L(e)`. `IsLeftmostLongestMatch` says when a factor of a word is the
leftmost and longest matching of `e` in that word, and `ReplaceAllSpec` is the conjunction
of the four defining equations of `replaceAll`, by induction on the length of the subject.
`replaceAll` records a function taking the subject, the pattern and the replacement,
packaged with a proof that it satisfies `ReplaceAllSpec` (reached downstream as
`❰replaceAll❱`), so the four equations constrain it. The pattern `e` occurs in both
definitions only through its language `e.matches'`, so the semantics depends only on `L(e)`;
in particular, which alternative of a union is tried first plays no role.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
(POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
https://arxiv.org/abs/1711.03363v1: Definition 2.1, Section 3.1, Definition 3.1,
Example 3.2, Definition 3.3 and Example 3.4.
-/

/-- **Leftmost and longest matching.** For a word `v = v₁ ++ u ++ v₂` over a finite
alphabet `Σ`, the factor `u` is the leftmost and longest matching of the regular expression
`e` in `v` if, when `ε ∉ L(e)`: `u ∈ L(e)`; for every strict prefix `v₁'` of `v₁`, the
word `v.drop v₁'.length` obtained by deleting `v₁'` from the front of `v` is not in
`L(e · Σ*)`; and `u ++ v₂' ∉ L(e)` for every nonempty prefix `v₂'` of `v₂`. When
`ε ∈ L(e)`: `u ∈ L(e)`, `v₁ = ε`, and `u ++ v₂' ∉ L(e)` for every nonempty prefix `v₂'`
of `v₂`. Here `L(e)` is `e.matches'` and `L(e · Σ*)` is `e.matches' * ⊤`, with `Σ*` the
universal language.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", POPL 2018, Definitions 3.1 and 3.3. -/
def IsLeftmostLongestMatch {α : Type*} [Finite α] (e : RegularExpression α)
    (v v₁ u v₂ : List α) : Prop :=
  (v = v₁ ++ u ++ v₂) ∧
    (([] ∉ e.matches' ∧
        u ∈ e.matches' ∧
        (∀ v₁' : List α, v₁' <+: v₁ → v₁' ≠ v₁ →
          v.drop v₁'.length ∉ e.matches' * (⊤ : Language α)) ∧
        (∀ v₂' : List α, v₂' <+: v₂ → v₂' ≠ [] → (u ++ v₂') ∉ e.matches')) ∨
      ([] ∈ e.matches' ∧
        u ∈ e.matches' ∧
        v₁ = [] ∧
        (∀ v₂' : List α, v₂' <+: v₂ → v₂' ≠ [] → (u ++ v₂') ∉ e.matches')))

/-- **Defining equations of leftmost-longest replaceAll.** For a candidate function `f`
taking the subject, the pattern and the replacement, the conjunction of the four equations
defining `replaceAll` by induction on the length `|u|` of the subject `u`: if `u` has no
factor in `L(e)` then `f u e v = u`; if `ε ∈ L(e)` and `u` itself is the leftmost and
longest matching of `e` in `u` then `f u e v = v`; if `ε ∈ L(e)`, `u = u₁ ++ [a] ++ u₂`
with `a ∈ Σ`, and `u₁` is the leftmost and longest matching of `e` in `u`, then
`f u e v = v ++ [a] ++ f u₂ e v`; if `ε ∉ L(e)`, `u = u₁ ++ u₂ ++ u₃`, and `u₂` is the
leftmost and longest matching of `e` in `u`, then `f u e v = u₁ ++ v ++ f u₃ e v`.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", POPL 2018, Definition 3.3. -/
def ReplaceAllSpec {α : Type*} [Finite α]
    (f : List α → RegularExpression α → List α → List α) : Prop :=
  (∀ (u v : List α) (e : RegularExpression α),
    (¬ ∃ (a b c : List α), u = a ++ b ++ c ∧ b ∈ e.matches') → f u e v = u) ∧
  (∀ (u v : List α) (e : RegularExpression α),
    [] ∈ e.matches' → IsLeftmostLongestMatch e u [] u [] → f u e v = v) ∧
  (∀ (u u₁ u₂ v : List α) (a : α) (e : RegularExpression α),
    [] ∈ e.matches' →
      u = u₁ ++ [a] ++ u₂ →
      IsLeftmostLongestMatch e u [] u₁ ([a] ++ u₂) →
      f u e v = v ++ [a] ++ f u₂ e v) ∧
  (∀ (u u₁ u₂ u₃ v : List α) (e : RegularExpression α),
    [] ∉ e.matches' →
      IsLeftmostLongestMatch e u u₁ u₂ u₃ →
      f u e v = u₁ ++ v ++ f u₃ e v)

/-- **Leftmost-longest replaceAll.** The certified `replaceAll` function: a function taking
the subject, the pattern and the replacement, together with a proof that it satisfies
`ReplaceAllSpec`. The carried function `(❰replaceAll❱).val` is thus defined by induction on
`|u|` by: `u` itself if `u` has no factor in `L(e)`; `v` if `ε ∈ L(e)` and `u` itself is
the leftmost and longest matching of `e` in `u`; `v ++ [a] ++ (❰replaceAll❱).val u₂ e v`
if `ε ∈ L(e)` with `u = u₁ ++ [a] ++ u₂` and `u₁` the leftmost and longest matching of `e`
in `u`; and `u₁ ++ v ++ (❰replaceAll❱).val u₃ e v` if `ε ∉ L(e)` with `u = u₁ ++ u₂ ++ u₃`
and `u₂` the leftmost and longest matching of `e` in `u`. The proof
`(❰replaceAll❱).property` forces the page's values, for example
`(❰replaceAll❱).val abab ab d = dd`, `(❰replaceAll❱).val baac a+ b = bbc`,
`(❰replaceAll❱).val aaaa ε d = dadadadad` and `(❰replaceAll❱).val baac a* b = bbbcb`.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
(POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
https://arxiv.org/abs/1711.03363v1: Definition 2.1, Section 3.1, Definition 3.1,
Example 3.2, Definition 3.3 and Example 3.4. -/
public def_wanted replaceAll {α : Type*} [Finite α] :
    { f : List α → RegularExpression α → List α → List α // ReplaceAllSpec f }

end Cslib.ReplaceAllWanted
