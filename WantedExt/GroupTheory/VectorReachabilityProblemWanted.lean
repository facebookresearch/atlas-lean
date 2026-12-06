/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup

@[expose] public section

namespace MathlibExt.GroupTheory.VectorReachabilityProblemWanted

/-- Specification of the vector reachability problem for `k` square integer matrices of
dimension `n` and integer row vectors `u` and `v`: provide a proposition that holds exactly
when a nonempty ordered product `X` of the generators satisfies `u X = v`.
The case `v = 0` is the vector mortality problem.

Source: V. Halava, T. Harju and M. Hirvensalo, *Undecidability bounds for integer matrices
using Claus instances*, International Journal of Foundations of Computer Science 18(5)
(2007), 931–948, doi:10.1142/S0129054107005066, Section 1, Problem 4, and Section 5
(authors' copy: https://users.utu.fi/harju/articles/HHH_ClausInst.pdf). -/
public def_wanted vectorReachabilityProblem (n k : ℕ)
    (M : Fin k → Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    { answer : Prop // answer ↔ ∃ X ∈ Matrix.generatedSemigroup M, Matrix.vecMul u X = v }

end MathlibExt.GroupTheory.VectorReachabilityProblemWanted
