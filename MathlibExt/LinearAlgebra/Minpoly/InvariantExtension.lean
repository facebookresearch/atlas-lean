/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The minimal polynomial of an operator with an invariant subspace

The minimal polynomial of the induced quotient operator sends the whole space into the invariant
subspace when evaluated at the original operator. The minimal polynomial of the restriction then
kills everything in its range.

## Main results

* `Module.End.minpoly_dvd_minpoly_restrict_mul_minpoly_mapQ`: the product of the two minimal
  polynomials annihilates the original operator, whether or not the invariant subspace splits off.
-/

public section

open Polynomial

namespace Module.End

private theorem intertwine_aeval_apply {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) {T : End K V} {S : End K W}
    (hf : Function.Semiconj f T S) (p : K[X]) (x : V) :
    f (aeval T p x) = aeval S p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul,
      pow_apply_eq_iterate]
    exact congrArg (a • ·) (hf.iterate_right n x)

/-- **A product bound for the minimal polynomial.** Let $T$ be an endomorphism of a vector
space $V$ over a field and let $U$ be a $T$-invariant subspace. The minimal polynomial of $T$
divides the product of the minimal polynomial of the restriction to $U$ and that of the induced
operator on $V/U$. Here an operator annihilated by no nonzero polynomial has minimal polynomial
zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 25(b), p. 153](https://linear.axler.net/LADR4e.pdf#page=167), for
finite-dimensional real or complex vector spaces. The extension to arbitrary fields and to
spaces of any dimension is derived here. -/
theorem minpoly_dvd_minpoly_restrict_mul_minpoly_mapQ {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : End K V) (U : Submodule K V) (hU : U ≤ U.comap T) :
    minpoly K T ∣ minpoly K (T.restrict hU) * minpoly K (U.mapQ U T hU) := by
  let S := T.restrict hU
  let Q := U.mapQ U T hU
  apply minpoly.dvd
  rw [map_mul]
  ext x
  let y := aeval T (minpoly K Q) x
  have hy : y ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    calc
      U.mkQ y = aeval Q (minpoly K Q) (U.mkQ x) :=
        intertwine_aeval_apply U.mkQ (fun _ ↦ rfl) _ x
      _ = 0 := by rw [minpoly.aeval, LinearMap.zero_apply]
  change aeval T (minpoly K S) y = 0
  calc
    aeval T (minpoly K S) y = U.subtype (aeval S (minpoly K S) ⟨y, hy⟩) :=
      (intertwine_aeval_apply U.subtype (fun _ ↦ rfl) _ ⟨y, hy⟩).symm
    _ = 0 := by rw [minpoly.aeval, LinearMap.zero_apply, map_zero]

end Module.End
