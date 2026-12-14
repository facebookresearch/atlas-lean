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
