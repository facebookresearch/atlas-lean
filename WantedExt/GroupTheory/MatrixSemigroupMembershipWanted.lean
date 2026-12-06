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

namespace MathlibExt.GroupTheory.MatrixSemigroupMembershipWanted

/-- The membership problem (matrix reachability) for a finite family `A` of `n × n`
integer matrices asks whether the target `X` lies in their generated semigroup, equivalently
whether `X` is an ordered product of one or more generators. The first index `i` and the
remaining indices `is` represent a word of length `is.length + 1`. The mortality problem is
exactly the instance `X = 0`.

Source: V. Halava, T. Harju and M. Hirvensalo, *Undecidability bounds for integer matrices
using Claus instances*, International Journal of Foundations of Computer Science
18(5):931–948 (2007), doi:10.1142/S0129054107005066, §1, Problem 3 and the following remark
in the [authors' copy](https://users.utu.fi/harju/articles/HHH_ClausInst.pdf). -/
public theorem_wanted membershipProblem_iff (n k : ℕ)
    (A : Fin k → Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℤ) :
    X ∈ Matrix.generatedSemigroup A ↔ ∃ (i : Fin k) (is : List (Fin k)),
      is.foldl (fun P j ↦ P * A j) (A i) = X

end MathlibExt.GroupTheory.MatrixSemigroupMembershipWanted
