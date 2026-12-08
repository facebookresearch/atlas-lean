/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.S2S

public section

namespace Cslib.Logic.S2SWanted

open Cslib.Logic.S2S

/-- Monadic second-order logic of two successors on the full binary tree of finite
binary words, including the empty word. The successors append a bit. Formulas have
node variables and arbitrary node-set variables, equality, successor and membership
atoms, Boolean connectives, and quantifiers over both sorts. S2S consists precisely
of the sentences true in this tree. Assignments of free set variables correspond
bijectively to infinite trees labelled by membership bits, preserving satisfaction.

Source: W. Thomas, "Languages, Automata, and Logic", Bericht 9607, Institut für
Informatik und Praktische Mathematik, Universität Kiel, May 1996,
Sections 2.1, 2.3 and the beginning of Section 6.3 (preprint numbering). -/
public theorem_wanted monadic_second_order_two_successors :
    (∀ (b : Bool) (u v : List Bool), Successor b u v ↔ v = u ++ [b]) ∧
    (∀ (n m : ℕ) (x : Fin n → List Bool) (A : Fin m → Set (List Bool)),
      (∀ (i j : Fin n), (Formula.eq i j).Realize x A ↔ x i = x j) ∧
      (∀ (b : Bool) (i j : Fin n),
        (Formula.succ b i j).Realize x A ↔ Successor b (x i) (x j)) ∧
      (∀ (i : Fin n) (j : Fin m), (Formula.mem i j).Realize x A ↔ x i ∈ A j) ∧
      ((Formula.bot : Formula n m).Realize x A ↔ False) ∧
      (∀ (p : Formula n m), (Formula.neg p).Realize x A ↔ ¬p.Realize x A) ∧
      (∀ (p q : Formula n m),
        (Formula.conj p q).Realize x A ↔ p.Realize x A ∧ q.Realize x A) ∧
      (∀ (p : Formula (n + 1) m),
        (Formula.allNode p).Realize x A ↔
          ∀ u : List Bool, p.Realize (Fin.cons u x) A) ∧
      (∀ (p : Formula (n + 1) m),
        (Formula.exNode p).Realize x A ↔
          ∃ u : List Bool, p.Realize (Fin.cons u x) A) ∧
      (∀ (p : Formula n (m + 1)),
        (Formula.allSet p).Realize x A ↔
          ∀ U : Set (List Bool), p.Realize x (Fin.cons U A)) ∧
      (∀ (p : Formula n (m + 1)),
        (Formula.exSet p).Realize x A ↔
          ∃ U : Set (List Bool), p.Realize x (Fin.cons U A))) ∧
    (∀ (p : Formula 0 0), p ∈ theory ↔ p.Realize Fin.elim0 Fin.elim0) ∧
    (∀ (m : ℕ),
      ∃ e : (Fin m → Set (List Bool)) ≃ (List Bool → Fin m → Bool),
        (∀ (A : Fin m → Set (List Bool)) (w : List Bool) (i : Fin m),
          e A w i = true ↔ w ∈ A i) ∧
        (∀ (p : Formula 0 m) (A : Fin m → Set (List Bool)),
          e A ∈ p.treeLanguage ↔ p.Realize Fin.elim0 A))

end Cslib.Logic.S2SWanted
