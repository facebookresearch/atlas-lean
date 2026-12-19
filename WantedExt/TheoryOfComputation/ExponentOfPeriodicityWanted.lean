/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions

/-!
# Exponent of periodicity

The exponent of periodicity of a word equation with a nonerasing solution. The word-level
definitions it uses are in
`CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity`.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.ExponentOfPeriodicityWanted

open Cslib.AutomatedReasoning.StringConstraints

/-- **Exponent of periodicity of a word equation.** For a word equation `U = V` over a
finite alphabet `A` that has a nonerasing solution, `per(U = V)` is the largest value of
`per(σ(U))` over its length-minimal solution words `σ`, and `per_A(U = V)` is the largest
value of `per_A(σ(U))` over the same solutions; each the greatest element of its set.
For an equation without nonerasing solutions neither quantity is defined.

Sources: Artur Jeż, "Recompression: a simple and powerful technique for word equations",
arXiv:1203.3705v3 (2014), <https://arxiv.org/abs/1203.3705v3> (published version
<https://doi.org/10.1145/2743014>; conference version
<https://doi.org/10.4230/LIPIcs.STACS.2013.233>), Definition 5 (Section 8); Volker Diekert,
"Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report
Nr. 1998/02, Universität Stuttgart (1998),
<https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content>
(also Chapter 12 of M. Lothaire, _Algebraic Combinatorics on Words_,
<https://doi.org/10.1017/CBO9781107326019.013>), Definition 2.4 (Section 2.2), where the same
notion is written `exp(w)`. -/
def_wanted exponentOfPeriodicity {α : Type u} {V : Type v} [Finite α]
    (e : WordEq α V) (h : ∃ σ, e.NonerasingSolution σ) : WordEqPeriodicity e

end Cslib.ExponentOfPeriodicityWanted
