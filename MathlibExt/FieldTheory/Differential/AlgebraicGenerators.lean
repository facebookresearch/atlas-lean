/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Derivations on algebraic functions of generators

Agreement on field generators propagates first to rational expressions, then to separable
algebraic functions of the generators by differentiation of the minimal polynomial.
-/

@[expose] public section

namespace Derivation

/-- If two `k`-derivations of a field `L` agree on a subset `S`, they agree at every element
of `L` separable over the intermediate field `k(S)`. Both `k` and `L` are fields, `L` is a
`k`-algebra, and the common target is an `L`-vector space with compatible `k`-action.
No algebraicity of the whole ambient field is required.

Sources: the minimal-polynomial differentiation argument in Mathlib's `Differential.algHom_deriv`;
the generator-set formulation is derived here. -/
theorem eq_on_separable_over_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L]
    {M : Type*} [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
    (d e : Derivation k L M) {S : Set L} (hS : Set.EqOn d e S) {z : L}
    (hz : IsSeparable (IntermediateField.adjoin k S) z) : d z = e z := by
  let K := IntermediateField.adjoin k S
  let D := d - e
  have hbase (a : K) : D (a : L) = 0 := by
    refine IntermediateField.adjoin_induction k (motive := fun x _ => D x = 0)
      (fun x hx => sub_eq_zero.mpr (hS hx)) (fun x => D.map_algebraMap x)
      (fun x y _ _ hx hy => by simp [map_add, hx, hy])
      (fun x _ hx => by simp [D.leibniz_inv, hx])
      (fun x y _ _ hx hy => by simp [D.leibniz, hx, hy]) a.property
  let p := minpoly K z
  have hcoeff : (D.compAlgebraMap K).mapCoeffs p = 0 := by
    ext i
    exact hbase (p.coeff i)
  have he := D.apply_aeval_eq (A := K) z p
  have hp : Polynomial.aeval z p = 0 := minpoly.aeval K z
  rw [hp, map_zero, hcoeff, map_zero, map_zero, zero_add] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left (hz.aeval_derivative_ne_zero hp))

end Derivation
