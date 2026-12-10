/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1128.lean` (google-deepmind/formal-conjectures, commit
d3588cd716dc8379c92b18dd8b6558a4f137b739):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1128
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Ordinal.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Cardinal Order
open scoped Cardinal Ordinal

namespace MathlibExt.Combinatorics.ErdosProblem1128Wanted

/-! Source record `FC-ErdosProblem1128`, ported from FormalConjectures
`ErdosProblems/1128.lean` (`def IsMonochromaticBox`, `theorem
erdos_1128.prikryMills`, `erdos_1128`,
`erdos_1128.variants.prikryMills_explicit`,
`erdos_1128.variants.two_dimensional_false`) and checked against
erdosproblems.com/1128. The historical positive proposition is preserved
as `monochromaticBoxClaim` (disproved); the abstract and explicit
Prikry–Mills counterexamples and the two-dimensional form are
unregistered companions. Status: claimed not to hold (unrefereed) (Prikry–Mills). -/

/-- Countable ordinal type, inlined from the private FC abbreviation
(pinned to `Ordinal.{0}`, i.e. living in `Type 1`, as upstream notes). -/
def Omega1 := {o : Ordinal.{0} // o < ω_ 1}

/-- A box is monochromatic if the colouring is constant on it. -/
def IsMonochromaticBox {A B C : Type*} (f : A → B → C → Fin 2)
    (A₁ : Set A) (B₁ : Set B) (C₁ : Set C) : Prop :=
  ∃ c : Fin 2, ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ c' ∈ C₁, f a b c' = c

/-- Every 2-colouring of an `ℵ₁³` box has a countable monochromatic
sub-box (disproved). -/
def monochromaticBoxClaim : Prop :=
  ∀ (A B C : Type) (_ : #A = Cardinal.aleph 1) (_ : #B = Cardinal.aleph 1)
    (_ : #C = Cardinal.aleph 1) (f : A → B → C → Fin 2),
    ∃ (A₁ : Set A) (B₁ : Set B) (C₁ : Set C),
      #A₁ = Cardinal.aleph 0 ∧ #B₁ = Cardinal.aleph 0 ∧ #C₁ = Cardinal.aleph 0 ∧
      IsMonochromaticBox f A₁ B₁ C₁

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ monochromaticBoxClaim

/-- The abstract Prikry–Mills counterexample (companion). -/
def prikryMillsAbstract : Prop :=
  ∃ (X : Type) (_ : #X = Cardinal.aleph 1) (f : X → X → X → Fin 2),
    ∀ (A₁ B₁ C₁ : Set X),
      #A₁ = Cardinal.aleph 0 → #B₁ = Cardinal.aleph 0 → #C₁ = Cardinal.aleph 0 →
      ¬ IsMonochromaticBox f A₁ B₁ C₁

/-- The explicit Prikry–Mills counterexample on `Ω₁³` (companion). -/
def prikryMillsExplicit : Prop :=
  ∃ (f : Omega1 → Omega1 → Omega1 → Fin 2),
    ∀ (A₁ B₁ C₁ : Set Omega1),
      #A₁ = Cardinal.aleph 0 → #B₁ = Cardinal.aleph 0 → #C₁ = Cardinal.aleph 0 →
      ¬ IsMonochromaticBox f A₁ B₁ C₁

/-- The two-dimensional form, as stated (companion). -/
def twoDimensionalNegation : Prop :=
  ¬ ∀ (f : Omega1 → Omega1 → Fin 2),
    ∃ (A₁ B₁ : Set Omega1),
      ¬ A₁.Countable ∧ ¬ B₁.Countable ∧
      ∃ c : Fin 2, ∀ a ∈ A₁, ∀ b ∈ B₁, f a b = c

/--
Claimed not to hold (unrefereed): The maintained page records the disproof (Prikry-Mills 1978, reported by
Todorcevic and Komjath) and its database status is 'disproved (Lean)'. A public, sorry-free Lean
file proves exactly this negation with an identical IsMonochromaticBox definition, using a ZFC
coherent-rank colouring of omega_1^3 (axioms reported: propext, Classical.choice, Quot.sound).
The original proof is unpublished; attribution here relies on the maintained tracker rather than
a direct examination of the Todorcevic or Komjath reports. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: T. F. Bloom, Erdos
Problem #1128 (last edited 30 Dec 2025, accessed 26 Nov 2026),
https://www.erdosproblems.com/1128; Erdos1128.lean (mirror of the plby lean-proofs
formalization), theorem erdos_1128,
https://github.com/Jayyhk/erdos-lean/blob/main/problems/1128/Erdos1128.lean; formal-conjectures
ErdosProblems/1128.lean,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1128.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1128`.
-/
public theorem_wanted monochromaticBoxClaim_refuted : ¬ monochromaticBoxClaim

end MathlibExt.Combinatorics.ErdosProblem1128Wanted
