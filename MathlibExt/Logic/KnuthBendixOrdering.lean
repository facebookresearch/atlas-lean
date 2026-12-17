/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.PiLex

/-!
# The Knuth–Bendix ordering

This module defines the Knuth–Bendix relation `KnuthBendixRel` on the terms of a first-order
language, for any weight function on the function symbols and the variables and any relation on
the function symbols as precedence, proves its recursive characterization `knuthBendixRel_iff`,
and supplies `knuthBendixOrdering`, the Knuth–Bendix ordering of an admissible weight function and
a strict partial precedence on a finite signature, from it.

## Main definitions

* `termWeight`: the weight of a term, the weights of its symbols and variables added up over their
  occurrences.
* `occurrenceCount`: the number of occurrences of a variable in a term.
* `KnuthBendixRel`: the Knuth–Bendix relation of an arbitrary weight function and precedence.
* `knuthBendixOrdering`: the Knuth–Bendix ordering with its recursive characterization.

## Main results

* `knuthBendixRel_iff`: `KnuthBendixRel` unfolded once, with the argument tuples of equal roots
  compared lexicographically (`Pi.Lex`).

## References

* [U. Waldmann, *Automated Reasoning I* (§4.5, p. 121)][waldmann2019ar1]
-/

@[expose] public section

namespace MathlibExt.Logic.KnuthBendixOrderingWanted

universe u v w

open FirstOrder.Language
open scoped BigOperators NNReal

/-- Function symbols tagged with their arities. -/
abbrev FunctionSymbol (L : FirstOrder.Language.{u, v}) : Type u :=
  Σ n, L.Functions n

/-- Extend symbol and variable weights additively to first-order terms. -/
noncomputable def termWeight {L : FirstOrder.Language.{u, v}} {X : Type w}
    (weight : FunctionSymbol L ⊕ X → ℝ≥0) : L.Term X → ℝ≥0
  | .var x => weight (.inr x)
  | .func (l := n) f ts => weight (.inl ⟨n, f⟩) + ∑ i, termWeight weight (ts i)

/-- Count occurrences of a particular variable, including repeated occurrences. -/
noncomputable def occurrenceCount {L : FirstOrder.Language.{u, v}} {X : Type w}
    (x : X) (t : L.Term X) : ℕ := by
  classical
  exact t.rec (fun y => if x = y then 1 else 0) (fun _ _ counts => ∑ i, counts i)

/-- **Knuth–Bendix relation.** Let $L$ be a first-order language, $X$ a type of variables, $<$ any
relation on the function symbols of $L$ tagged with their arities, read as the precedence
$f \succ g$ when $g < f$, and $w$ any map from these symbols and the variables to the nonnegative
reals, extended to terms by $w(f(t_1, \dots, t_n)) = w(f) + \sum_{i=1}^{n} w(t_i)$. Write $\#(x, t)$
for the number of occurrences of the variable $x$ in the term $t$. The relation
$\succ_{\mathrm{kbo}}$ on terms is defined by recursion on its first argument:
$s \succ_{\mathrm{kbo}} t$ if and only if $\#(x, s) \ge \#(x, t)$ for every variable $x \in X$ and
either $w(s) > w(t)$, or $w(s) = w(t)$ and one of the following holds:

- (a) $t = x$ and $s = f^n(x)$ for a variable $x$, a unary symbol $f$ and some $n \ge 1$, where
  $f^n(x)$ is $f$ applied $n$ times to $x$;
- (b) $s = f(s_1, \dots, s_m)$, $t = g(t_1, \dots, t_n)$ and $f \succ g$;
- (c) $s = f(s_1, \dots, s_m)$ and $t = f(t_1, \dots, t_m)$ have the same root symbol $f$, and
  for some $i$, $s_j = t_j$ for every $j < i$ and $s_i \succ_{\mathrm{kbo}} t_i$.

Source: introduced here, for the Knuth–Bendix ordering of
[U. Waldmann, *Automated Reasoning I* (§4.5, p. 121)][waldmann2019ar1], which defines it for a
finite signature, a strict partial order as precedence and a weight function with
$w(x) = w_0 > 0$ for every variable $x$, $w(c) \ge w_0$ for every constant $c$, and every unary
symbol of weight $0$ above every other symbol in the precedence. -/
def KnuthBendixRel {L : FirstOrder.Language.{u, v}} {X : Type w} [LT (FunctionSymbol L)]
    (weight : FunctionSymbol L ⊕ X → ℝ≥0) : L.Term X → L.Term X → Prop
  | s, t =>
    (∀ x : X, occurrenceCount x t ≤ occurrenceCount x s) ∧
      (termWeight weight s > termWeight weight t ∨
        termWeight weight s = termWeight weight t ∧
          ((∃ (x : X) (f : L.Functions 1) (n : ℕ),
              1 ≤ n ∧ t = .var x ∧ s = (Functions.apply₁ f)^[n] (.var x)) ∨
            (∃ (m n : ℕ) (f : L.Functions m) (g : L.Functions n)
                (ss : Fin m → L.Term X) (ts : Fin n → L.Term X),
              s = .func f ss ∧ t = .func g ts ∧ (⟨m, f⟩ : FunctionSymbol L) > ⟨n, g⟩) ∨
            match s with
            | .var _ => False
            | .func f ss => ∃ ts, t = .func f ts ∧
                ∃ i, (∀ j, j < i → ss j = ts j) ∧ KnuthBendixRel weight (ss i) (ts i)))

-- `KnuthBendixRel` unfolded once, with case (c) comparing the argument tuples by `Pi.Lex`.
theorem knuthBendixRel_iff {L : FirstOrder.Language.{u, v}} {X : Type w} [LT (FunctionSymbol L)]
    (weight : FunctionSymbol L ⊕ X → ℝ≥0) (s t : L.Term X) :
    KnuthBendixRel weight s t ↔
      (∀ x : X, occurrenceCount x t ≤ occurrenceCount x s) ∧
        (termWeight weight s > termWeight weight t ∨
          termWeight weight s = termWeight weight t ∧
            ((∃ (x : X) (f : L.Functions 1) (n : ℕ),
                1 ≤ n ∧ t = .var x ∧ s = (Functions.apply₁ f)^[n] (.var x)) ∨
              (∃ (m n : ℕ) (f : L.Functions m) (g : L.Functions n)
                  (ss : Fin m → L.Term X) (ts : Fin n → L.Term X),
                s = .func f ss ∧ t = .func g ts ∧ (⟨m, f⟩ : FunctionSymbol L) > ⟨n, g⟩) ∨
              (∃ (m : ℕ) (f : L.Functions m) (ss ts : Fin m → L.Term X),
                s = .func f ss ∧ t = .func f ts ∧
                  Pi.Lex (· < ·) (KnuthBendixRel weight) ss ts))) := by
  cases s with
  | var _ =>
    rw [KnuthBendixRel]
    refine and_congr_right fun _ => or_congr_right <| and_congr_right fun _ =>
      or_congr_right <| or_congr_right ⟨False.elim, ?_⟩
    rintro ⟨_, _, _, _, h, -⟩
    cases h
  | func f ss =>
    rw [KnuthBendixRel]
    refine and_congr_right fun _ => or_congr_right <| and_congr_right fun _ =>
      or_congr_right <| or_congr_right ⟨?_, ?_⟩
    · rintro ⟨ts, rfl, h⟩
      exact ⟨_, f, ss, ts, rfl, rfl, h⟩
    · rintro ⟨_, _, _, ts, h, rfl, h'⟩
      cases h
      exact ⟨ts, rfl, h'⟩

-- `KnuthBendixRel` and `knuthBendixRel_iff` give this ordering; neither uses the finiteness
-- of the signature, `w₀` or the admissibility hypotheses.
set_option linter.unusedVariables false in
/-- The Knuth–Bendix ordering on terms over a finite signature, for an admissible weight
function and strict partial precedence. The precedence is the strict `>` relation of the
supplied partial order on all arity-tagged function symbols. Variables have a common positive
weight, constants have at least that weight, and every zero-weight unary symbol exceeds every
other symbol in the precedence. Binary and higher-arity symbols may have weight zero.

The returned relation satisfies exactly the variable-occurrence condition — every variable
occurs at least as often in `s` as in `t` — and the greater-weight or equal-weight cases:
a positive iterate of one unary symbol over a variable, greater root precedence, or equal
roots with lexicographically greater arguments under the same relation.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §4.5, p. 121,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. This specifies the ordering definition;
the subsequent simplification-ordering theorem is separate.
-/
@[nolint unusedArguments]
def knuthBendixOrdering
    (L : FirstOrder.Language.{u, v}) (X : Type w)
    [Finite (FunctionSymbol L)] [PartialOrder (FunctionSymbol L)]
    (weight : FunctionSymbol L ⊕ X → ℝ≥0) (w₀ : ℝ≥0)
    (h_pos : 0 < w₀)
    (h_variables : ∀ x : X, weight (.inr x) = w₀)
    (h_constants : ∀ c : L.Functions 0, w₀ ≤ weight (.inl ⟨0, c⟩))
    (h_unary : ∀ f : L.Functions 1, weight (.inl ⟨1, f⟩) = 0 →
      ∀ g : FunctionSymbol L, g ≠ ⟨1, f⟩ → (⟨1, f⟩ : FunctionSymbol L) > g) :
    { kbo : L.Term X → L.Term X → Prop //
      ∀ s t : L.Term X, kbo s t ↔
        (∀ x : X, occurrenceCount x t ≤ occurrenceCount x s) ∧
        (termWeight weight s > termWeight weight t ∨
          termWeight weight s = termWeight weight t ∧
            ((∃ (x : X) (f : L.Functions 1) (n : ℕ),
                1 ≤ n ∧ t = .var x ∧ s = (Functions.apply₁ f)^[n] (.var x)) ∨
              (∃ (m n : ℕ) (f : L.Functions m) (g : L.Functions n)
                  (ss : Fin m → L.Term X) (ts : Fin n → L.Term X),
                s = .func f ss ∧ t = .func g ts ∧
                  (⟨m, f⟩ : FunctionSymbol L) > ⟨n, g⟩) ∨
              (∃ (m : ℕ) (f : L.Functions m) (ss ts : Fin m → L.Term X),
                s = .func f ss ∧ t = .func f ts ∧ Pi.Lex (· < ·) kbo ss ts))) } :=
  ⟨KnuthBendixRel weight, knuthBendixRel_iff weight⟩

end MathlibExt.Logic.KnuthBendixOrderingWanted
