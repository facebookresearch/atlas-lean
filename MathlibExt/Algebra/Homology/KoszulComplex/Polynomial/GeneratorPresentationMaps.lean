/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.LiftedGeneratorMaps
public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.ModuleCoefficientHomology

/-!
# Original polynomial coefficient maps followed by compatible generator presentations

For an arbitrary coefficient map `f : R →+* S`, let `P = S[I]` and let a P-linear map `a`
take the original free variable module `I →₀ P` to a supplied P-module `N`. A functional `y`
on `N` satisfies `y.comp a = finsuppFunctional P X`. This is structural compatibility of the
given generators and functionals. The resulting native module chain map combines the existing
polynomial coefficient map with the existing exterior-power map of `a`.

The original coefficient-ring, variable and target-module universes remain independent. The
output is the original R complex lifted and mapped into the lifted target Koszul model,
restricted along `MvPolynomial.map f`. Original signed differentials, finite exterior words
and the native quotient augmentation retain their actual maps. Subsequent compatible linear
generator changes compose in source-first order. No invertibility of `f` or `a` is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w t h

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {I : Type v} [LinearOrder I]
variable {N : Type t} [AddCommGroup N] [Module (MvPolynomial I S) N]

local notation "Pᴿ" => MvPolynomial I R
local notation "Pˢ" => MvPolynomial I S
local notation "Vᴿ" => I →₀ Pᴿ
local notation "Vˢ" => I →₀ Pˢ
local notation "xˢ" => finsuppFunctional Pˢ (MvPolynomial.X : I → Pˢ)
local notation "Uᴿ" => ModuleCat.uliftFunctor.{max u v w t h, max u v} Pᴿ
local notation "Uᴺ" => ModuleCat.uliftFunctor.{max u v w t h, max v w t} Pˢ
local notation "F" f => Uᴺ ⋙ ModuleCat.restrictScalars.{max u v w t h} (MvPolynomial.map f)
local notation "Kᴿ" => (Uᴿ.mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (polynomialComplex (I := I) R)
local notation "Kᴺ" f y => ((F f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (complex Pˢ N y)

private theorem original_d (n : ℕ) : Kᴿ.d (n + 1) n =
    Uᴿ.map (ModuleCat.ofHom
      (differential Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X) n)) := by
  change Uᴿ.map ((complex Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X)).d (n + 1) n) = _
  rw [complex_d_succ]

private theorem target_d (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ) (n : ℕ) :
    (Kᴺ f y).d (n + 1) n = (F f).map (ModuleCat.ofHom (differential Pˢ N y n)) := by
  change (F f).map ((complex Pˢ N y).d (n + 1) n) = _
  rw [complex_d_succ]

/-- The actual polynomial coefficient map followed by the supplied compatible generator map. -/
def polynomialPresentationMap (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) : Kᴿ ⟶ Kᴺ f y :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (X := Kᴿ.X n) (Y := (Kᴺ f y).X n)
      { toFun := fun z => ULift.up
          (exteriorPower.map n a (polynomialExteriorBaseMap f n z.down))
        map_add' := by
          intro z q
          change ULift.up (exteriorPower.map n a
            (polynomialExteriorBaseMap f n (z.down + q.down))) =
              ULift.up (exteriorPower.map n a (polynomialExteriorBaseMap f n z.down) +
                exteriorPower.map n a (polynomialExteriorBaseMap f n q.down))
          rw [map_add, map_add]
        map_smul' := by
          intro p z
          change ULift.up (exteriorPower.map n a
            (polynomialExteriorBaseMap f n (p • z.down))) =
              ULift.up (MvPolynomial.map f p •
                exteriorPower.map n a (polynomialExteriorBaseMap f n z.down))
          rw [polynomialExteriorBaseMap_smul, map_smul] })
    (fun n => by
      rw [original_d, target_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro z
      change ULift.up (differential Pˢ N y n
        (exteriorPower.map (n + 1) a (polynomialExteriorBaseMap f (n + 1) z.down))) =
          ULift.up (exteriorPower.map n a (polynomialExteriorBaseMap f n
            (differential Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X) n z.down)))
      have hd := LinearMap.congr_fun
        (differential_naturality Pˢ Vˢ xˢ y a hxy n)
          (polynomialExteriorBaseMap f (n + 1) z.down)
      rw [← polynomialExteriorBaseMap_differential] at hd
      exact congrArg ULift.up hd)

/-- Every original degree component retains the existing coefficient and exterior maps. -/
@[simp]
theorem polynomialPresentationMap_apply (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (n : ℕ) (z : Kᴿ.X n) :
    ((polynomialPresentationMap f y a hxy).f n).hom z =
      ULift.up (exteriorPower.map n a (polynomialExteriorBaseMap f n z.down)) := rfl

/-- An original finite exterior word retains its coefficient and the actual generator image. -/
theorem polynomialPresentationMap_smul_basis (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (n : ℕ) (p : Pᴿ)
    (s : Set.powersetCard I n) :
    ((polynomialPresentationMap f y a hxy).f n).hom
        (ULift.up (p • polynomialExteriorBasis R n s)) =
      ULift.up (MvPolynomial.map f p • exteriorPower.map n a (polynomialExteriorBasis S n s)) := by
  rw [polynomialPresentationMap_apply, ULift.down_up,
    polynomialExteriorBaseMap_smul_basis, map_smul]

/-- The original ordered finite wedge is mapped through the given linear generators. -/
theorem polynomialPresentationMap_basis_ιMulti (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (n : ℕ) (s : Set.powersetCard I n) :
    ((polynomialPresentationMap f y a hxy).f n).hom
        (ULift.up (polynomialExteriorBasis R n s)) = ULift.up (exteriorPower.ιMulti Pˢ n
          (fun j => a (Finsupp.single (Set.powersetCard.ofFinEmbEquiv.symm s j) 1))) := by
  have hs := polynomialPresentationMap_smul_basis f y a hxy n 1 s
  simp only [one_smul, map_one] at hs
  rw [hs, polynomialExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  apply congrArg (fun z => ULift.up (exteriorPower.ιMulti Pˢ n z))
  funext j
  rw [Finsupp.coe_basisSingleOne]
  rfl

/-- Degree-zero native scalar comparison retains the original polynomial coefficient image. -/
theorem polynomialPresentationMap_zeroEquiv (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (z : Kᴿ.X 0) :
    exteriorPower.zeroEquiv Pˢ N ((((polynomialPresentationMap f y a hxy).f 0).hom z).down) =
      MvPolynomial.map f (exteriorPower.zeroEquiv Pᴿ Vᴿ z.down) := by
  rw [polynomialPresentationMap_apply, ULift.down_up]
  have ha := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality a)
    (polynomialExteriorBaseMap f 0 z.down)
  exact ha.trans (polynomialExteriorBaseMap_zeroEquiv f z.down)

/-- The actual target quotient augmentation has the original mapped degree-zero scalar. -/
theorem polynomialPresentationMap_augmentation_reader (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (z : Kᴿ.X 0) :
    ((augmentation Pˢ N y).f 0).hom
        ((((polynomialPresentationMap f y a hxy).f 0).hom z).down) =
      ULift.up (Ideal.Quotient.mk (ideal Pˢ N y)
        (MvPolynomial.map f (exteriorPower.zeroEquiv Pᴿ Vᴿ z.down))) := by
  rw [augmentation_f_zero_apply, augmentationLinearLifted_apply, augmentationLinear_apply,
    polynomialPresentationMap_zeroEquiv]

/-- Native compatibility gives the original successor differential square, without a new premise. -/
theorem polynomialPresentationMap_differential (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (a : Vˢ →ₗ[Pˢ] N) (hxy : y.comp a = xˢ) (n : ℕ) (z : Kᴿ.X (n + 1)) :
    ((Kᴺ f y).d (n + 1) n).hom (((polynomialPresentationMap f y a hxy).f (n + 1)).hom z) =
      ((polynomialPresentationMap f y a hxy).f n).hom ((Kᴿ.d (n + 1) n).hom z) :=
  ConcreteCategory.congr_hom ((polynomialPresentationMap f y a hxy).comm (n + 1) n) z

universe z

variable {Q : Type z} [AddCommGroup Q] [Module Pˢ Q]

/-- Subsequent compatible generator changes compose at the same native ambient height. -/
theorem polynomialPresentationMap_comp_generator (f : R →+* S) (y : N →ₗ[Pˢ] Pˢ)
    (q : Q →ₗ[Pˢ] Pˢ) (a : Vˢ →ₗ[Pˢ] N) (b : N →ₗ[Pˢ] Q)
    (hxy : y.comp a = xˢ) (hyq : q.comp b = y) :
    polynomialPresentationMap.{u, v, w, t, max z h} f y a hxy ≫
        ((ModuleCat.restrictScalars.{max u v w t z h} (MvPolynomial.map f)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (liftedGeneratorMap.{max v w, t, z, max u h} Pˢ y q b hyq) =
      polynomialPresentationMap.{u, v, w, z, max t h} f q (b.comp a)
        (by rw [← LinearMap.comp_assoc, hyq, hxy]) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro p
  change ULift.up (exteriorPower.map n b
      (exteriorPower.map n a (polynomialExteriorBaseMap f n p.down))) =
    ULift.up (exteriorPower.map n (b.comp a) (polynomialExteriorBaseMap f n p.down))
  simp only [exteriorPower.map_comp, LinearMap.comp_apply]

/-- Identity generators recover the actual published polynomial coefficient map. -/
theorem polynomialPresentationMap_identity (f : R →+* S) :
    polynomialPresentationMap.{u, v, w, max v w, 0} (I := I) f xˢ LinearMap.id (by simp) =
      polynomialModuleCoefficientMap f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro p
  change ULift.up (exteriorPower.map n (LinearMap.id : Vˢ →ₗ[Pˢ] Vˢ)
    (polynomialExteriorBaseMap f n p.down)) = ULift.up (polynomialExteriorBaseMap f n p.down)
  rw [exteriorPower.map_id]

end KoszulComplex
