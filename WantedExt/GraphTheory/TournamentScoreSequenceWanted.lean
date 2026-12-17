/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Counting tournaments with a specified number of circular triads

Statements from Ian R. Harris and Ryan P. A. McShane,
"Counting Tournaments with a Specified Number of
Circular Triads", *Journal of Integer Sequences* 27
(2024), Article 24.8.7
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.html>).

A tournament on `Fin n` is encoded by `T i j = true`
for "`i` beats `j`", with `score T i` the outdegree of
`i`. A circular triad is a 3-subset in which every
vertex has outdegree exactly `1` (a directed 3-cycle,
as opposed to a transitive triple with outdegrees
`2, 1, 0`), and reducibility is the existence of a
nonempty proper subset losing all its games against
the complement. Landau's theorem, the reducibility
criterion, and the circular-triad count were verified
exhaustively/randomly for small `n` against these
definitions.

Propositions 2 and 3 are the sum and product rules for
exponential generating functions of labeled structures
whose counts depend only on the number of players.
`atomCount n d` is the paper's `N(n, d)` (non-trivial
atoms, i.e. irreducible tournaments on `n ≥ 2` players,
with `d` circular triads) and `tournamentCount n d` its
`g_d(n)`; Theorems 8 and 10 are stated with these.

The tournament definitions and Theorems 1, 4, 5, 6 and 8
are proved in
`MathlibExt.Combinatorics.Digraph.TournamentScoreSequence`,
Propositions 2 and 3 in
`MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction`,
and the atomic generators and Theorem 10 in
`MathlibExt.Combinatorics.Digraph.TournamentCircularTriadEGF`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction
public import MathlibExt.Combinatorics.Digraph.TournamentCircularTriadEGF
public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
