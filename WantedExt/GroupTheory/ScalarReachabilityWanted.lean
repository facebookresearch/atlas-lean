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

namespace MathlibExt.GroupTheory.ScalarReachabilityWanted

/-- Scalar reachability for `k` integer `n × n` matrices `M`, integer vectors `u`, `v`, and
an integer scalar `a` is the proposition that some matrix `N` in their generated semigroup
satisfies `v N uᵀ = a`, represented by `dotProduct v (Matrix.mulVec N u) = a`.
The generated semigroup consists of nonempty ordered products; the identity is not adjoined.

Source: V. Halava, T. Harju and M. Hirvensalo, *Undecidability bounds for integer matrices using
Claus instances*, International Journal of Foundations of Computer Science 18(5):931–948 (2007),
doi:10.1142/S0129054107005066, Section 1, Problem 5, and the remark after Theorem 9 in Section 3
of the authors' copy. -/
public def_wanted scalarReachability (n k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin n → ℤ) (a : ℤ) :
    {reachable : Prop // reachable ↔ ∃ N : Matrix (Fin n) (Fin n) ℤ,
      N ∈ Matrix.generatedSemigroup M ∧ dotProduct v (Matrix.mulVec N u) = a}

end MathlibExt.GroupTheory.ScalarReachabilityWanted
