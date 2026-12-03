/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

namespace MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted

/-- **The dimension of a central simple algebra is a square.** Let `k` be a field and `A` a
finite-dimensional central simple `k`-algebra. Then the dimension of `A` over `k` is the square
of some natural number `n`: `Module.finrank k A = n ^ 2`. In particular, a division ring that is
finite-dimensional over its center has square dimension over its center, since it is a central
simple algebra over its center.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter IV, Corollary 2.16
("For a central simple algebra A over k, [A : k] is a square"), p. 131,
https://www.jmilne.org/math/CourseNotes/CFT.pdf. -/
public theorem_wanted finrank_centralSimple_eq_sq {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Algebra.IsCentral k A] [IsSimpleRing A] :
    ∃ n : ℕ, Module.finrank k A = n ^ 2

end MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted
