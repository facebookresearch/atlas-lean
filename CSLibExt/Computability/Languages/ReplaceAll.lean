/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions

/-!
# Leftmost-longest matching and the defining equations of replaceAll

For a regular expression `e` over a finite alphabet `Σ`, with language `L(e)` given by Mathlib's
`RegularExpression.matches'`, `IsLeftmostLongestMatch` says when a factor of a word is the
leftmost and longest matching of `e` in that word, and `ReplaceAllSpec` is the conjunction of
the four equations that define the leftmost-longest `replaceAll` function by induction on the
length of the subject. The match conditions inspect `e` only through its language `L(e)`.

## References

* T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
  constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
  (POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
  Definitions 3.1 and 3.3.
-/

@[expose] public section

namespace Cslib.Language.ReplaceAll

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

end Cslib.Language.ReplaceAll
