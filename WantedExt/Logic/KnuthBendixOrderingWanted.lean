/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.PiLex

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

/-- **Knuth–Bendix ordering.** Let $\Sigma$ be a finite signature with set of function symbols
$\Omega$, let $X$ be the set of variables, let $\succ$ be a strict partial ordering (the
*precedence*) on $\Omega$, and let $w : \Omega \cup X \to \mathbb R_{\ge 0}$ be a *weight function*
satisfying the *admissibility conditions*:

-  $w(x) = w_0$ for every variable $x \in X$, for a fixed real $w_0 > 0$;
-  $w(c) \ge w_0$ for every constant $c \in \Omega$;
-  if $w(f) = 0$ for some unary $f \in \Omega$, then $f \succ g$ for every $g \in \Omega$ with
  $g \ne f$.

A binary or higher-arity symbol may have weight zero: besides nonnegativity there is no lower bound
on its weight. The maximality condition concerns zero-weight **unary** symbols. Extend $w$ to terms
by $w(f(t_1, \dots, t_n)) = w(f) + \sum_{i=1}^n w(t_i)$, and write $\#(x, t)$ for the number of
occurrences of $x$ in $t$.

The *Knuth–Bendix ordering* $\succ_{\mathrm{kbo}}$ on $T_\Sigma(X)$ induced by $\succ$ and $w$ is
defined by: $s \succ_{\mathrm{kbo}} t$ if and only if

1.  $\#(x, s) \ge \#(x, t)$ for all variables $x$, and $w(s) > w(t)$, or
2.  $\#(x, s) \ge \#(x, t)$ for all variables $x$, $w(s) = w(t)$, and
   -  (a) $t = x$ and $s = f^n(x)$ for a variable $x$, a unary symbol $f$ and some $n \ge 1$, where
     $f^n(x)$ is $f$ applied $n$ times to $x$, or
   -  (b) $s = f(s_1, \dots, s_m)$, $t = g(t_1, \dots, t_n)$ and $f \succ g$, or
   -  (c) $s = f(s_1, \dots, s_m)$, $t = f(t_1, \dots, t_m)$ and
     $(s_1, \dots, s_m) \mathrel{(\succ_{\mathrm{kbo}})_{\mathrm{lex}}} (t_1, \dots, t_m)$, the
     $m$-fold lexicographic combination of $\succ_{\mathrm{kbo}}$.

The variable condition compares numbers of occurrences, not only sets of variables.

Source: U. Waldmann, [*Automated
Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20,
§4.5, p. 121, admissibility, recursive weight and cases (1), (2a)–(2c). Theorem 4.31, immediately
following, is the separate simplification-ordering theorem. -/
def_wanted knuthBendixOrdering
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
                s = .func f ss ∧ t = .func f ts ∧ Pi.Lex (· < ·) kbo ss ts))) }

end MathlibExt.Logic.KnuthBendixOrderingWanted
