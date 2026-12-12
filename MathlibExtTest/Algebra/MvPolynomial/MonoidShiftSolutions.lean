/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MvPolynomial.MonoidShiftSolutions

/-! # Examples of solutions of systems of `M`-polynomial equations -/

namespace MPolynomialSolutionsTest

open MPolynomial

variable {M A B ι : Type*} [Monoid M] [CommRing A] [MulSemiringAction M A] [CommRing B]
  [MulSemiringAction M B]

/-- Every family solves the empty system. -/
private theorem empty_system (h : A →+*[M] B) (x : ι → B) :
    IsSolution h (∅ : Set (MPolynomial M A ι)) x :=
  fun _ hf => absurd hf (Set.notMem_empty _)

/-- The value of the shifted unknown `σ^u(X_i)` at `x` is `σ^u(x i)`. -/
private theorem value_X (h : A →+*[M] B) (x : ι → B) (u : M) (i : ι) :
    (lift ι h x).1 (X (u, i)) = u • x i :=
  specialize_X h x u i

/-- A one-equation system `σ^u(X_i) - C a = 0` is solved exactly when `σ^u(x i) = h a`. -/
private theorem single_equation (h : A →+*[M] B) (x : ι → B) (u : M) (i : ι) (a : A) :
    IsSolution h {X (u, i) - C a} x ↔ u • x i = h a := by
  simp only [IsSolution, Set.mem_singleton_iff, forall_eq, map_sub, lift_apply, specialize_X,
    specialize_C, sub_eq_zero]

/-- A solution of a system solves every subsystem. -/
private theorem subsystem (h : A →+*[M] B) (x : ι → B) {F G : Set (MPolynomial M A ι)}
    (hFG : F ⊆ G) (hx : IsSolution h G x) : IsSolution h F x :=
  fun f hf => hx f (hFG hf)

end MPolynomialSolutionsTest
