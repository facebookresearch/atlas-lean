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
public import MathlibExt.Combinatorics.ErdosProblem1128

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

end MathlibExt.Combinatorics.ErdosProblem1128Wanted
