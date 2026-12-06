/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Identities and Hadamard products of generalized sequences

Statement from Vladimir V. Kruchinin and Maria Y. Perminova,
"Identities and Hadamard Product of the Generalized Fibonacci,
Lucas, Catalan, and Harmonic Numbers", *Journal of Integer
Sequences* 28 (2025), Article 25.8.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL28/Perminova/perm3.html>).

The paper's generalized Fibonacci and Lucas numbers have
generating functions `x / (1 - a x - b x ^ 2)` and
`(2 - a x) / (1 - a x - b x ^ 2)`, so they are the Lucas
sequences `U(P, Q)` and `V(P, Q)` with `P = a` and `Q = -b`,
here `MetaMathlibExt.lucasU` and `MetaMathlibExt.lucasV`.
Note this is only an integer specialization of the paper's
Proposition 1: the paper allows real parameters `a, b`
(cf. `MetaMathlibExt.AbGeneralizedFibonacciSequence`),
whereas `LucasSequenceParams` requires integer `P, Q`
with `Q ≠ 0`, i.e. integer `a` and nonzero integer `b`.
That identity is proved in
`MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition`,
which this module re-exports.

Theorem 2, Theorem 3 and Corollaries 4 and 5 use the same
integer specialization (`a = P`, `b = -Q`). Theorem 3 is
stated analytically near `0`; Corollaries 4 and 5 are stated
as identities of formal power series over `ℚ`, the square
roots being the power series with constant term `1`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardCatalanLucasV
public import MathlibExt.NumberTheory.Recurrences.KruchininPerminovaCatalanLucasU
public import MathlibExt.NumberTheory.Recurrences.HarmonicLucasGeneratingFunction
