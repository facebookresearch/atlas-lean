/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Fluted first-order formulas

A fluted atom uses the final consecutive slots of its context, in order. Quantifiers
bind the final slot only. The variables are the slots of Mathlib's bounded syntax;
no function applications or named free variables are used.

Source: I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*,
Annals of Pure and Applied Logic 173 (2022), article 103042, doi:10.1016/j.apal.2021.103042.
Locators follow [arXiv:2006.11169v1](https://arxiv.org/abs/2006.11169v1), §2, pp. 4–6.
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormula

universe u v w

variable {L : Language.{u, v}} {n k : ℕ}

/-- Apply a relation of arity `k` to the last `k` of `n` slots in increasing order.
In particular, a nullary relation needs no slots. -/
def flutedAtom (r : L.Relations k) (h : k ≤ n) : L.BoundedFormula Empty n :=
  .rel r fun i => .var (.inr (Fin.cast (Nat.sub_add_cancel h) (Fin.natAdd (n - k) i)))

/-- The fluted fragment with at most `width` variable slots, where equality of the last
two slots is allowed only when `withEquality` is true. Falsity and implication generate
the Boolean connectives; existential quantification is obtained by duality. All
intermediate contexts, including those under quantifiers, obey `width`. The unbounded
fragment consists of formulas with a derivation at some finite `width`. -/
inductive IsFluted (withEquality : Bool) (width : ℕ) : ∀ {n : ℕ},
    L.BoundedFormula Empty n → Prop
  | relation {n k : ℕ} (r : L.Relations k) (h : k ≤ n) (hn : n ≤ width) :
      IsFluted withEquality width (flutedAtom r h)
  | equality {n : ℕ} (h : withEquality = true) (hn : n + 2 ≤ width) :
      IsFluted withEquality width
        (.equal (.var (.inr (Fin.last n).castSucc)) (.var (.inr (Fin.last (n + 1)))))
  | falsum {n : ℕ} (hn : n ≤ width) :
      IsFluted withEquality width (.falsum (n := n))
  | imp {n : ℕ} {p q : L.BoundedFormula Empty n} :
      IsFluted withEquality width p → IsFluted withEquality width q →
        IsFluted withEquality width (p.imp q)
  | all {n : ℕ} {p : L.BoundedFormula Empty (n + 1)} :
      IsFluted withEquality width p → IsFluted withEquality width p.all

/-- Satisfiability of a fluted sentence in a nonempty model whose designated binary
relations are transitive. Set `finite` to true to require a finite model. The width and
permission for equality constrain the syntax; the designated relations constrain only
the model, not which atoms can appear. -/
def FlutedSatisfiable (withEquality : Bool) (width : ℕ) (designated : Finset (L.Relations 2))
    (finite : Bool) (p : L.Sentence) : Prop :=
  IsFluted withEquality width p ∧
    ∃ (M : Type w) (s : L.Structure M),
      Nonempty M ∧ (finite = true → Finite M) ∧
      (∀ r ∈ designated, Transitive (fun x y : M => @Structure.RelMap L M s 2 r ![x, y])) ∧
      @Sentence.Realize L M s p

end FirstOrder.Language.BoundedFormula
