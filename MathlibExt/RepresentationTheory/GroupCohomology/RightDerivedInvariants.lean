/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.InvariantsHom
public import MathlibExt.CategoryTheory.Abelian.Ext.RightDerivedLinearCoyoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Ordinary derived invariants and native group cohomology

Represent invariants by the actual trivial rank-one object. The injective
Hom/Ext comparison and the native bar-resolution cochain comparison give the
additive equivalence to native group cohomology. Coefficient compatibility is
proved at native cochain coordinates before passing through homology and Ext.
The native group-cohomology API here uses one universe for the ring, group
and coefficient carrier; the abstract Grothendieck API keeps its independent
category universes.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]
variable [HasInjectiveResolutions (Rep.{u} k G)] [HasExt.{u} (Rep.{u} k G)]
variable {M M' : Rep.{u} k G}

/-- The linear/Abelian Ext comparison uses the actual native bar resolution. -/
def abelianExtIso (M : Rep.{u} k G) (n : ℕ) :
    groupCohomology M n ≅ ModuleCat.of k (Abelian.Ext (Rep.trivial k G k) M n) :=
  groupCohomologyIsoExt M n ≪≫
    (Rep.barResolution k G).isoFirstVariableLinearExt k n M

/-- The same map is the homology of the native bar cochain comparison followed by
its actual cocycle-to-Ext map. -/
lemma abelianExtIso_hom (M : Rep.{u} k G) (n : ℕ) :
    (abelianExtIso M n).hom =
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n ≫
        ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M n).hom := by
  change (HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n ≫
      ((Rep.barResolution k G).isoExt (R := k) n M).inv) ≫
    ((Rep.barResolution k G).isoExt (R := k) n M).hom ≫
      ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M n).hom = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- Coefficient maps agree before homology, on the native free-bar coordinates. -/
lemma inhomogeneousCochainsIso_coefficient (f : M ⟶ M') :
    cochainsMap (MonoidHom.id G) f ≫ (inhomogeneousCochainsIso M').hom =
      (inhomogeneousCochainsIso M).hom ≫
        (Rep.barResolution k G).linearYonedaCoefficientMap k f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (Rep.freeLiftLEquiv k G (Fin n → G) M').injective
  funext x
  change
    (Rep.freeLiftLEquiv k G (Fin n → G) M')
        ((Rep.freeLiftLEquiv k G (Fin n → G) M').symm (fun y => f.hom (z y))) x =
      f.hom ((Rep.freeLiftLEquiv k G (Fin n → G) M)
        ((Rep.freeLiftLEquiv k G (Fin n → G) M).symm z) x)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The cohomology/Ext coefficient square is earned from the previous cochain square. -/
@[reassoc]
lemma abelianExtIso_naturality (f : M ⟶ M') (n : ℕ) :
    map (MonoidHom.id G) f n ≫ (abelianExtIso M' n).hom =
      (abelianExtIso M n).hom ≫
        (Abelian.linearExtFunctorObj k (Rep.trivial k G k) n).map f := by
  have h := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (inhomogeneousCochainsIso_coefficient f)
  have h' : HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id G) f) n ≫
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso M').hom n =
    HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n ≫
      HomologicalComplex.homologyMap
        ((Rep.barResolution k G).linearYonedaCoefficientMap k f) n :=
    (HomologicalComplex.homologyMap_comp
      (cochainsMap (MonoidHom.id G) f) (inhomogeneousCochainsIso M').hom n).symm.trans
        (h.trans (HomologicalComplex.homologyMap_comp (inhomogeneousCochainsIso M).hom
          ((Rep.barResolution k G).linearYonedaCoefficientMap k f) n))
  rw [abelianExtIso_hom, abelianExtIso_hom]
  change HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id G) f) n ≫ _ = _
  exact (Category.assoc
    (HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id G) f) n)
    (HomologicalComplex.homologyMap (inhomogeneousCochainsIso M').hom n)
    ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M' n).hom).symm.trans
      ((congrArg (fun a => a ≫
        ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M' n).hom) h').trans
        ((Category.assoc
          (HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n)
          (HomologicalComplex.homologyMap
            ((Rep.barResolution k G).linearYonedaCoefficientMap k f) n)
          ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M' n).hom).trans
            ((congrArg (fun a =>
              HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n ≫ a)
                ((Rep.barResolution k G).linearYonedaHomologyIsoExt_naturality k f n)).trans
                  (Category.assoc
                    (HomologicalComplex.homologyMap (inhomogeneousCochainsIso M).hom n)
                    ((Rep.barResolution k G).linearYonedaHomologyIsoExt k M n).hom
                    ((Abelian.linearExtFunctorObj k (Rep.trivial k G k) n).map f)).symm)))

/-- Ordinary derived invariants are compared with native cohomology by constructed
rank-one, injective and bar-resolution maps. -/
def rightDerivedInvariantsAddEquiv (M : Rep.{u} k G) (I : InjectiveResolution M) (n : ℕ) :
    ↥(((Rep.invariantsFunctor k G).rightDerived n).obj M) ≃+ groupCohomology M n :=
  (((Rep.rightDerivedInvariantsHomIso (k := k) (G := G) n).app M).toLinearEquiv.toAddEquiv).trans
    ((CategoryTheory.DerivedCoyoneda.rightDerivedLinearCoyonedaObjAddEquiv
      k (Rep.trivial k G k) I n).trans
      (abelianExtIso M n).symm.toLinearEquiv.toAddEquiv)

/-- The actual coefficient map is preserved through both resolution comparisons. -/
lemma rightDerivedInvariantsAddEquiv_naturality
    (I : InjectiveResolution M) (I' : InjectiveResolution M') {f : M ⟶ M'}
    (φ : InjectiveResolution.Hom I I' f) (n : ℕ)
    (a : ↥(((Rep.invariantsFunctor k G).rightDerived n).obj M)) :
    rightDerivedInvariantsAddEquiv M' I' n
        (((Rep.invariantsFunctor k G).rightDerived n).map f a) =
      map (MonoidHom.id G) f n (rightDerivedInvariantsAddEquiv M I n a) := by
  apply (ModuleCat.mono_iff_injective (abelianExtIso M' n).hom).1 inferInstance
  have h := ConcreteCategory.congr_hom
    ((Rep.rightDerivedInvariantsHomIso (k := k) (G := G) n).hom.naturality f) a
  have hI := CategoryTheory.DerivedCoyoneda.rightDerivedLinearCoyonedaObjAddEquiv_naturality
    k (Rep.trivial k G k) I n I' φ
      (((Rep.rightDerivedInvariantsHomIso (k := k) (G := G) n).hom.app M) a)
  have hC := ConcreteCategory.congr_hom (abelianExtIso_naturality f n)
    (rightDerivedInvariantsAddEquiv M I n a)
  simp only [rightDerivedInvariantsAddEquiv, AddEquiv.trans_apply,
    Iso.inv_hom_id_apply] at *
  rw [h]
  exact hI.trans hC.symm

end groupCohomology
