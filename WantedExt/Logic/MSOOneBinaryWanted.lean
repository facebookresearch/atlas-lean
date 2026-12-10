/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Monadic second-order logic with one binary relation
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.StandardTranslation
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Logic.MSOOneBinaryWanted

/-- Formulas of `MSO(r)` with `n` individual variables and `m` set variables in scope
(de Bruijn `Fin` indices, so each sort has countably many variables). The first-order
atoms are equality and the binary `r`-atom, reusing the frame-language relation symbols
`Cslib.Modal.FrameRelations` (at arity 2 the only symbol); membership atoms `P(x)` add
the monadic second order. `⊥` and `→` generate the Boolean connectives, and `all` /
`allSet` quantify over the two sorts. -/
inductive MSOFormula : ℕ → ℕ → Type where
  | bot {n m : ℕ} : MSOFormula n m
  | eq {n m : ℕ} (x y : Fin n) : MSOFormula n m
  | rel {n m : ℕ} : Cslib.Modal.FrameRelations 2 → Fin n → Fin n → MSOFormula n m
  | mem {n m : ℕ} (x : Fin n) (X : Fin m) : MSOFormula n m
  | imp {n m : ℕ} (φ ψ : MSOFormula n m) : MSOFormula n m
  | all {n m : ℕ} (φ : MSOFormula (n + 1) m) : MSOFormula n m
  | allSet {n m : ℕ} (φ : MSOFormula n (m + 1)) : MSOFormula n m

/-- An `MSO(r)` sentence has no free variable of either kind. -/
abbrev MSOSentence := MSOFormula 0 0

/-- Negation in the implication/falsity basis. -/
def MSOFormula.neg {n m : ℕ} (φ : MSOFormula n m) : MSOFormula n m := .imp φ .bot

/-- Existential quantification over individuals. -/
def MSOFormula.ex {n m : ℕ} (φ : MSOFormula (n + 1) m) : MSOFormula n m :=
  (MSOFormula.all φ.neg).neg

/-- Existential quantification over sets. -/
def MSOFormula.exSet {n m : ℕ} (φ : MSOFormula n (m + 1)) : MSOFormula n m :=
  (MSOFormula.allSet φ.neg).neg

/-- Satisfaction in the structure `(W, r)` under separate individual and set assignments:
individual variables range over `W` and set quantifiers range over all subsets of `W`;
each binder extends only its own assignment. -/
def MSOFormula.realize {W : Type} (r : W → W → Prop) :
    {n m : ℕ} → MSOFormula n m → (Fin n → W) → (Fin m → Set W) → Prop
  | _, _, .bot, _, _ => False
  | _, _, .eq x y, elem, _ => elem x = elem y
  | _, _, .rel Cslib.Modal.FrameRelations.relR x y, elem, _ => r (elem x) (elem y)
  | _, _, .mem x X, elem, sets => elem x ∈ sets X
  | _, _, .imp φ ψ, elem, sets => φ.realize r elem sets → ψ.realize r elem sets
  | _, _, .all φ, elem, sets => ∀ a, φ.realize r (Fin.cons a elem) sets
  | _, _, .allSet φ, elem, sets => ∀ S : Set W, φ.realize r elem (Fin.cons S sets)

/-- Truth of a sentence in the structure `(W, r)`: both assignments are empty. -/
def MSOFormula.holds (φ : MSOSentence) {W : Type} (r : W → W → Prop) : Prop :=
  φ.realize r Fin.elim0 Fin.elim0

/-- Monadic second-order logic with one binary relation, `MSO(r)`: the consequence relation
on sentences. `E φ ψ` holds exactly when every structure - a nonempty domain `W` with an
arbitrary binary relation `r` - satisfying `φ` also satisfies `ψ`. Consequence is
unrestricted: over arbitrary structures, neither finite structures only nor trees.
Source: P. A. Bonatti, C. Lutz and F. Wolter, "The Complexity of Circumscription in
Description Logic", Journal of Artificial Intelligence Research 35 (2009), 717-773,
doi:10.1613/jair.2763, §5, pp. 745-746. -/
public def_wanted msoOneBinary : { E : MSOSentence → MSOSentence → Prop //
  ∀ φ ψ, E φ ψ ↔
    ∀ (W : Type) (r : W → W → Prop) [Nonempty W], φ.holds r → ψ.holds r }

end Cslib.Logic.MSOOneBinaryWanted
