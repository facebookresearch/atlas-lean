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
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivations on algebraic functions of generators

Agreement on field generators propagates first to rational expressions, then to separable
algebraic functions of the generators by differentiation of the minimal polynomial.
-/

@[expose] public section

namespace Derivation

/-- If two `k`-derivations of a field `L` agree on a subset `S`, they agree at every element
of `L` separable over the intermediate field `k(S)`. Both `k` and `L` are fields, `L` is a
`k`-algebra, and their common additive target has module structures over both `k` and `L`.
No algebraicity of the whole ambient field is required.

Sources: the minimal-polynomial differentiation argument in Mathlib's `Differential.algHom_deriv`;
the generator-set formulation is derived here. -/
theorem eq_on_separable_over_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L]
    {M : Type*} [AddCommGroup M] [Module k M] [Module L M]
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

namespace MvPolynomial

/-- For a field `k`, let `F` be a fraction field of `k[Xᵢ | i : ι]`, with the compatible
`k`-algebra structure. Any prescribed family of velocities `vᵢ ∈ F` is realized by a
`k`-derivation of `F` on the coordinate functions. This includes rational velocities and
arbitrary (also empty) index types.

Sources: the universal property of polynomial derivations (`MvPolynomial.mkDerivation`) and
étale base change for Kähler differentials (`KaehlerDifferential.isBaseChange_of_formallyEtale`);
the fraction-field coordinate statement is derived here. -/
theorem exists_derivation_on_fraction_coordinates {k ι F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra (MvPolynomial ι k) F] [IsScalarTower k (MvPolynomial ι k) F]
    [IsFractionRing (MvPolynomial ι k) F] (v : ι → F) :
    ∃ d : Derivation k F F, ∀ i, d (algebraMap (MvPolynomial ι k) F (X i)) = v i := by
  let R := MvPolynomial ι k
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let d : Derivation k R F := mkDerivation k v
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale k R F
  let g := h.lift d.liftKaehlerDifferential
  refine ⟨g.compDer (KaehlerDifferential.D k F), fun i => ?_⟩
  change g (KaehlerDifferential.D k F (algebraMap R F (X i))) = v i
  rw [← KaehlerDifferential.map_D k k R F]
  exact (h.lift_eq _ _).trans ((d.liftKaehlerDifferential_comp_D _).trans (mkDerivation_X k v i))

end MvPolynomial
