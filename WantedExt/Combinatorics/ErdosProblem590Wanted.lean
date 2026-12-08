/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/590.lean` (google-deepmind/formal-conjectures, commit
691a43d8bdeb9e653ed9f2b9e0f6afd480799d54):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 590
-/
module

public import MathlibExt.SetTheory.Cardinal.SimpleGraph
public import Mathlib.SetTheory.Ordinal.Exponential
public import Batteries.Util.ProofWanted

@[expose] public section

open Cardinal Ordinal

universe u

namespace MathlibExt.Combinatorics.ErdosProblem590Wanted

/-! Source record `FC-ErdosProblem590`, ported from FormalConjectures
`ErdosProblems/590.lean` (`theorem erdos_590` and its `two`,
`ge_three_false`, and `finite_cardinal` variants) and checked against
erdosproblems.com/590. `OrdinalCardinalRamsey` is MathlibExt's (ported from
FC's `FormalConjecturesForMathlib`). Status: resolved (Chang [Ch72], Specker
[Sp57], Milnor, Larson [La73]). -/

/-- The `ω^ω` Ramsey statement (established). -/
def ramseyOmegaOmega : Prop :=
  OrdinalCardinalRamsey (ω ^ ω : Ordinal.{u}) (ω ^ ω : Ordinal.{u}) (3 : Cardinal.{u})

/-- The `ω^2` Ramsey statement (established). -/
def ramseyOmega2 : Prop :=
  OrdinalCardinalRamsey (ω ^ 2 : Ordinal.{u}) (ω ^ 2 : Ordinal.{u}) (3 : Cardinal.{u})

/-- No `ω^n` Ramsey statement for `n ≥ 3` (established negative). -/
def noRamseyOmegaN : Prop :=
  ∀ {n : ℕ}, 3 ≤ n →
    ¬ OrdinalCardinalRamsey (ω ^ (n : Ordinal.{u})) (ω ^ (n : Ordinal.{u})) (3 : Cardinal.{u})

/-- The finite-cardinal `ω^ω` Ramsey statements (established). -/
def ramseyFiniteCardinal : Prop :=
  ∀ (m : ℕ),
    OrdinalCardinalRamsey (ω ^ ω : Ordinal.{u}) (ω ^ ω : Ordinal.{u}) (m : Cardinal.{u})

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Chang [Ch72]: omega^omega -> (omega^omega, 3)^2, per erdosproblems.com/590.
Source: Erdős Problems #590, https://www.erdosproblems.com/590. Moved from
`OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem_wanted ramseyOmegaOmega_holds : ramseyOmegaOmega

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Specker [Sp57]: omega^2 -> (omega^2, 3)^2, per erdosproblems.com/590. Source:
Erdős Problems #590, https://www.erdosproblems.com/590. Moved from
`OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem_wanted ramseyOmega2_holds : ramseyOmega2

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Specker [Sp57]: the relation fails for omega^n with 3 <= n < omega; the
target states this negation, per erdosproblems.com/590. Source: Erdős Problems #590,
https://www.erdosproblems.com/590. Moved from `OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem_wanted noRamseyOmegaN_holds : noRamseyOmegaN

/--
Resolved true: Each target matches one recorded theorem: OrdinalCardinalRamsey is the 2-colour
pair partition relation (red clique of order type beta or blue clique of cardinality c).
ramseyFiniteCardinal for m = 0, 1, 2 is trivial and m >= 3 is Milner/Larson; noRamseyOmegaN is
itself the negative statement Specker proved, so its polarity is holds. All four hold. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
This target holds: Milner (extending Chang) and Larson [La73]: omega^omega -> (omega^omega, m)^2
for every finite m (m <= 2 trivial), per erdosproblems.com/590. Source: Erdős Problems #590,
https://www.erdosproblems.com/590. Moved from `OpenConjectures/Combinatorics/ErdosProblem590`.
-/
public theorem_wanted ramseyFiniteCardinal_holds : ramseyFiniteCardinal

end MathlibExt.Combinatorics.ErdosProblem590Wanted
