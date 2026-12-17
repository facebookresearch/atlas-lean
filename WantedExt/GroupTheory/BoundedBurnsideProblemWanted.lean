/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/Wikipedia/BoundedBurnsideProblem.lean` (google-deepmind/formal-conjectures,
commit 599cfdfc8758de33186b134b3da34563305b7e9c):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Bounded Burnside problem
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.GroupTheory.Finiteness
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnsideProblemWanted

/-! Source record `FC-BoundedBurnsideProblem`, ported from FormalConjectures
`Wikipedia/BoundedBurnsideProblem.lean`. A finitely generated group of
bounded exponent need not be finite (Novikov–Adian). Status: resolved
(false as stated). -/

/-- The bounded Burnside statement: every finitely generated group in which
`g ^ n = 1` for all `g` is finite. False as stated. -/
@[nolint defsWithUnderscore] -- Registered target name (metadata.json, README).
def bounded_burnside_problem : Prop :=
  ∀ (G : Type) [Group G] (_fin_gen : Group.FG G)
    (n : ℕ) (_hn : n > 0) (_bounded : ∀ g : G, g ^ n = 1), Finite G

/--
**Negative answer to the bounded Burnside problem for some exponents.** Novikov and Adian showed
that for odd n>=665 (Novikov-Adian, Adian) the free Burnside group B(2,n)
is finitely generated, satisfies g^n=1, and is infinite, so the universal finiteness statement
is false. The encoding (G : Type, Group.FG, n>0, exponent condition) admits this witness. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: Burnside problem, Wikipedia, https://en.wikipedia.org/wiki/Burnside_problem; S. I.
Adian, The Burnside Problem and Identities in Groups (1979),
https://doi.org/10.1007/978-3-642-66932-3. Moved from
`OpenConjectures/GroupTheory/BoundedBurnsideProblem`.
-/
public theorem_wanted bounded_burnside_problem_refuted : ¬ bounded_burnside_problem

end MathlibExt.GroupTheory.BoundedBurnsideProblemWanted
