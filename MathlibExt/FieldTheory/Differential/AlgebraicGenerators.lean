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
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Etale.Field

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

/-- If `A` is formally étale over the polynomial algebra `k[Xᵢ]`, where `k` and `A` are
commutative rings and the `k`-actions are compatible, every family of velocities in `A` extends
to a `k`-derivation of `A` on the images of the variables. This applies in particular to
separable algebraic extensions of a polynomial fraction field.

Sources: the universal polynomial derivation `MvPolynomial.mkDerivation` and formally étale
base change for Kähler differentials in Mathlib; the coordinate statement is derived here. -/
theorem exists_derivation_of_etale_coordinates {k ι A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    [Algebra.FormallyEtale (MvPolynomial ι k) A] (v : ι → A) :
    ∃ d : Derivation k A A, ∀ i, d (algebraMap (MvPolynomial ι k) A (X i)) = v i := by
  let R := MvPolynomial ι k
  let d : Derivation k R A := mkDerivation k v
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale k R A
  let g := h.lift d.liftKaehlerDifferential
  refine ⟨g.compDer (KaehlerDifferential.D k A), fun i => ?_⟩
  change g (KaehlerDifferential.D k A (algebraMap R A (X i))) = v i
  rw [← KaehlerDifferential.map_D k k R A]
  exact (h.lift_eq _ _).trans ((d.liftKaehlerDifferential_comp_D _).trans (mkDerivation_X k v i))

/-- Let `k` and `A` be commutative rings, `A` a formally étale `k[Xᵢ]`-algebra compatibly
over `k`, and `M` an additive group with compatible scalar actions over all three rings. Two
`k`-derivations from `A` to `M` agreeing at the images of all `Xᵢ` coincide everywhere.

Sources: universal property of Kähler differentials and their formally étale base change in
Mathlib (`KaehlerDifferential.isBaseChange_of_formallyEtale`); derived here. -/
theorem derivation_ext_of_etale_coordinates {k ι A M : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    [Algebra.FormallyEtale (MvPolynomial ι k) A] [AddCommGroup M] [Module k M] [Module A M]
    [Module (MvPolynomial ι k) M] [IsScalarTower (MvPolynomial ι k) A M]
    [IsScalarTower k (MvPolynomial ι k) M] [IsScalarTower k A M] (d e : Derivation k A M)
    (hcoord : ∀ i, d (algebraMap (MvPolynomial ι k) A (X i)) =
      e (algebraMap (MvPolynomial ι k) A (X i))) : d = e := by
  let R := MvPolynomial ι k
  have hr : d.compAlgebraMap R = e.compAlgebraMap R := derivation_ext hcoord
  have hl : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply (KaehlerDifferential.isBaseChange_of_formallyEtale k R A).algHom_ext'
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro r
    simp only [Derivation.coe_comp, Function.comp_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Derivation.coeFn_coe, KaehlerDifferential.map_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hr r
  exact Derivation.ext fun a => by
    simpa using LinearMap.congr_fun hl (KaehlerDifferential.D k A a)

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
  have : Algebra.FormallyEtale (MvPolynomial ι k) F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial ι k))
  exact exists_derivation_of_etale_coordinates v

end MvPolynomial

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- For a field extension `A/k` of characteristic zero with transcendence basis `x`, every
assignment of velocities `vᵢ ∈ A` on that basis is realized by a `k`-derivation on `A`,
including for an infinite transcendence basis.

Sources: extension of derivations via formally étale base change for Kähler differentials in
Mathlib; here applied to the rational function field of a transcendence basis and its separable
algebraic extension. -/
theorem IsTranscendenceBasis.exists_derivation_with_values {k ι A : Type*} [Field k]
    [CharZero k] [Field A] [Algebra k A] {x : ι → A} (hx : IsTranscendenceBasis k x) (v : ι → A) :
    ∃ d : Derivation k A A, ∀ i, d (x i) = v i := by
  let R := MvPolynomial ι k
  let G := Algebra.adjoin k (Set.range x)
  let F := IntermediateField.adjoin k (Set.range x)
  let e : R ≃ₐ[k] G := hx.1.aevalEquiv
  let : Algebra R F := ((algebraMap G F).comp e.toRingEquiv.toRingHom).toAlgebra
  let : Algebra R A := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsFractionRing R F := IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  have : IsScalarTower R F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r =>
    (MvPolynomial.aeval_C x r).symm
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic F A := hx.isAlgebraic_field
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale F A := Algebra.FormallyEtale.of_isSeparable F A
  have : Algebra.FormallyEtale R A := Algebra.FormallyEtale.comp R F A
  obtain ⟨d, hd⟩ := MvPolynomial.exists_derivation_of_etale_coordinates (k := k) v
  exact ⟨d, fun i => (congrArg d (MvPolynomial.aeval_X x i)).symm.trans (hd i)⟩
