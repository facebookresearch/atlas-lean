/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Pi

namespace WantedExt.AlgebraicGeometry.FiniteAbelianGroupTorsionWanted

attribute [local instance] AddSubgroup.torsionBy.zmodModule

/-- Let `n ≥ 1` and `r ≥ 0` be natural numbers and `H` a finite abelian group.
If the subgroup `H[m] = {h | m • h = 0}` has order `m ^ r` for every positive
divisor `m` of `n`, then `H[n]` is a free `ZMod n`-module of rank `r`, expressed
as a linear equivalence with `Fin r → ZMod n`. This includes `n = 1` and `r = 0`.

Source: J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I,
Remark 7.3, p. 34, <https://www.jmilne.org/math/CourseNotes/AV.pdf>. -/
public theorem_wanted torsionBy_linearEquiv_of_card
    (n r : ℕ) (H : Type*) [AddCommGroup H] [Finite H] (hn : 0 < n)
    (hcard : ∀ m : ℕ, 0 < m → m ∣ n → Nat.card (AddSubgroup.torsionBy H (m : ℤ)) = m ^ r) :
    Nonempty ((AddSubgroup.torsionBy H (n : ℤ)) ≃ₗ[ZMod n] (Fin r → ZMod n))

end WantedExt.AlgebraicGeometry.FiniteAbelianGroupTorsionWanted
