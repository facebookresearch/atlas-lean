/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Positive first-order logic on words
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.OrderWordLanguage
public import Mathlib.Computability.Language
public import Mathlib.ModelTheory.Semantics

@[expose] public section

namespace Cslib.Logic.FOPlusMonotoneWanted

open Cslib.Logic.FOL FirstOrder.Language

/-- The pointwise order on words: `u ≤ v` iff `u` and `v` have equal length and each
letter of `u` is below the corresponding letter of `v`. -/
def wordLe {A : Type*} [PartialOrder A] (u v : List A) : Prop :=
  ∃ h : u.length = v.length, ∀ i : Fin u.length, u.get i ≤ v.get (Fin.cast h i)

/-- The upward-closed set `↑a = {b : a ≤ b}` of letters above `a`. -/
def upLetter {A : Type*} [PartialOrder A] (a : A) : Set A :=
  {b | a ≤ b}

/-- Formulas of positive first-order logic `FO⁺` over an ordered alphabet, with `n` free
variables as de Bruijn indices: upward-closed letter tests `↑a(x)`, the position orders
`x ≤ y` and `x < y`, disjunction, conjunction, and both quantifiers. There is no negation. -/
inductive FOPlus (A : Type*) : ℕ → Type _
  /-- Upward-closed letter test `↑a(x)`: true at positions carrying `a` or a larger letter. -/
  | up {n : ℕ} (a : A) (x : Fin n) : FOPlus A n
  /-- Non-strict order `x ≤ y` on positions. -/
  | le {n : ℕ} (x y : Fin n) : FOPlus A n
  /-- Strict order `x < y` on positions. -/
  | lt {n : ℕ} (x y : Fin n) : FOPlus A n
  /-- Disjunction. -/
  | or {n : ℕ} (φ ψ : FOPlus A n) : FOPlus A n
  /-- Conjunction. -/
  | and {n : ℕ} (φ ψ : FOPlus A n) : FOPlus A n
  /-- Existential quantification over positions. -/
  | ex {n : ℕ} (φ : FOPlus A (n + 1)) : FOPlus A n
  /-- Universal quantification over positions. -/
  | all {n : ℕ} (φ : FOPlus A (n + 1)) : FOPlus A n

/-- A sentence is a closed `FO⁺` formula. -/
abbrev FOPlus.Sentence (A : Type*) := FOPlus A 0

/-- Satisfaction of an `FO⁺` formula in a word: variables range over the positions
`Fin u.length`; `↑a(x)` holds iff the letter at `x` lies in `↑a`, and the order atoms,
connectives and quantifiers have their usual meaning. -/
def FOPlus.Realize {A : Type*} [PartialOrder A] (u : List A) :
    {n : ℕ} → FOPlus A n → (Fin n → Fin u.length) → Prop
  | _, .up a x, v => u.get (v x) ∈ upLetter a
  | _, .le x y, v => v x ≤ v y
  | _, .lt x y, v => v x < v y
  | _, .or φ ψ, v => φ.Realize u v ∨ ψ.Realize u v
  | _, .and φ ψ, v => φ.Realize u v ∧ ψ.Realize u v
  | _, .ex φ, v => ∃ i : Fin u.length, φ.Realize u (Fin.cons i v)
  | _, .all φ, v => ∀ i : Fin u.length, φ.Realize u (Fin.cons i v)

/-- The language defined by a sentence: `{u : u ⊨ φ}`. -/
def FOPlus.languageOf {A : Type*} [PartialOrder A] (φ : FOPlus.Sentence A) : Language A :=
  {u : List A | φ.Realize u Fin.elim0}

/-- A language is monotone if it is closed under raising letters: `u ∈ L` and `u ≤ v`
imply `v ∈ L`. -/
def IsMonotone {A : Type*} [PartialOrder A] (L : Language A) : Prop :=
  ∀ u v : List A, u ∈ L → wordLe u v → v ∈ L

/-- A language is `FO⁺`-definable if some `FO⁺` sentence defines it. -/
def IsFOPlusDefinable {A : Type*} [PartialOrder A] (L : Language A) : Prop :=
  ∃ φ : FOPlus.Sentence A, L = φ.languageOf

/-- Finite words as first-order structures over `orderWordLanguage`: the carrier is the set
of positions, `<` is the usual strict order on positions, and each letter predicate holds
exactly at the positions carrying that letter. -/
@[instance_reducible]
def finWordStructure {A : Type*} (u : List A) : (orderWordLanguage A).Structure (Fin u.length) where
  RelMap {n} (r : OrderWordRel A n) :=
    match r with
    | .lt => fun v => v 0 < v 1
    | .letter a => fun v => u.get (v 0) = a

/-- A language is first-order definable if some first-order sentence over the word language
defines it. -/
def IsFODefinable {A : Type*} (L : Language A) : Prop :=
  ∃ φ : (orderWordLanguage A).Sentence,
    L = {u : List A | @Sentence.Realize (orderWordLanguage A) (Fin u.length) (finWordStructure u) φ}

/-- Every `FO⁺`-definable language over a finite ordered alphabet is monotone and
first-order definable: the `FO⁺` constructs are all preserved under raising letters, and
each upward-closed letter test is a finite disjunction of exact letter predicates.
Source: Denis Kuperberg, "Positive First-order Logic on Words and Graphs", Logical Methods
in Computer Science 19(3), 2023, paper 7, doi:10.46298/lmcs-19(3:7)2023; numbering of
arXiv:2201.11619v5: Section 2 (ordered alphabets, monotone languages), Section 3.1
(syntax and semantics of `FO⁺`) and Lemma 3.5 (Section 3.2). -/
public theorem_wanted foPlus_definable_monotone {A : Type*} [PartialOrder A] [Finite A]
    (L : Language A) (hL : IsFOPlusDefinable L) : IsMonotone L ∧ IsFODefinable L

end Cslib.Logic.FOPlusMonotoneWanted
