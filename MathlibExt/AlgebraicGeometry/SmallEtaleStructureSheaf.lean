/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.RingQuot
public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public noncomputable section
namespace AlgebraicGeometry
open CategoryTheory Opposite
universe u

/-- Testing global sections against a commutative ring is represented by its spectrum. -/
private def gammaTestIso (A : CommRingCat.{u}) :
    Scheme.Γ ⋙ coyoneda.obj (op A) ≅ yoneda.obj (Scheme.Spec.obj (op A)) :=
  NatIso.ofComponents (fun U =>
    Equiv.toIso
      { toFun := fun f => (ΓSpec.adjunction.homEquiv U.unop (op A)) f.op
        invFun := fun f => ((ΓSpec.adjunction.homEquiv U.unop (op A)).symm f).unop
        left_inv := fun f => congrArg Quiver.Hom.unop
          ((ΓSpec.adjunction.homEquiv U.unop (op A)).symm_apply_apply f.op)
        right_inv := fun f => (ΓSpec.adjunction.homEquiv U.unop (op A)).apply_symm_apply f }) (by
    intro U V f
    ext x
    exact ΓSpec.adjunction.homEquiv_naturality_left f.unop x.op)

/-- Global sections are a sheaf of commutative rings for any subcanonical topology on schemes. -/
theorem Scheme.isSheaf_globalSections (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
    Presheaf.IsSheaf J Scheme.Γ := by
  intro A
  let P := yoneda.obj (Scheme.Spec.obj (op A))
  have hP : Presieve.IsSheaf J P := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  exact Presieve.isSheaf_iso J (gammaTestIso A).symm hP

/-- The relations imposing commutativity on a ring. -/
private def swapProducts (R : Type u) [Ring R] (x y : R) : Prop :=
  ∃ a b : R, x = a * b ∧ y = b * a

/-- The commutative ring universal for maps from `R` to commutative rings. -/
private noncomputable instance commuteRingInst (R : RingCat.{u}) :
    CommRing (RingQuot (swapProducts R)) := by
  let rr : Ring (RingQuot (swapProducts R)) := inferInstance
  exact { rr with
      mul_comm := fun x y => by
        obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective (swapProducts R) x
        obtain ⟨b, rfl⟩ := RingQuot.mkRingHom_surjective (swapProducts R) y
        rw [← map_mul, ← map_mul]
        exact RingQuot.mkRingHom_rel (show swapProducts R (a * b) (b * a) from ⟨a, b, rfl, rfl⟩) }

private noncomputable abbrev commuteRing (R : RingCat.{u}) : CommRingCat.{u} :=
  CommRingCat.of (RingQuot (swapProducts R))

private noncomputable def commuteLift (R : RingCat.{u}) (T : CommRingCat.{u})
    (f : R ⟶ (forget₂ CommRingCat RingCat).obj T) : commuteRing R ⟶ T := by
  let φ : R →+* T := f.hom
  have w : ∀ ⦃x y : R⦄, swapProducts R x y → φ x = φ y := by
    rintro x y ⟨a, b, rfl, rfl⟩
    rw [φ.map_mul, φ.map_mul]
    exact mul_comm (φ a) (φ b)
  exact CommRingCat.ofHom (RingQuot.lift (r := swapProducts R) ⟨φ, w⟩)

private theorem commuteLift_mk (R : RingCat.{u}) (T : CommRingCat.{u})
    (f : R ⟶ (forget₂ CommRingCat RingCat).obj T) (x : R) :
    (commuteLift R T f).hom (RingQuot.mkRingHom (swapProducts R) x) = f.hom x := by
  unfold commuteLift
  exact RingQuot.lift_mkRingHom_apply (r := swapProducts R) (f.hom : R →+* T) _ x

private noncomputable def commuteHomEquiv (R : RingCat.{u}) (T : CommRingCat.{u}) :
    (R ⟶ (forget₂ CommRingCat RingCat).obj T) ≃ (commuteRing R ⟶ T) where
  toFun := commuteLift R T
  invFun g := RingCat.ofHom (g.hom.comp (RingQuot.mkRingHom (swapProducts R)))
  left_inv f := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    exact commuteLift_mk R T f x
  right_inv g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective (swapProducts R) z
    exact commuteLift_mk R T (RingCat.ofHom (g.hom.comp (RingQuot.mkRingHom (swapProducts R)))) x

/-- Testing the underlying ring against `R` is represented in commutative rings by
its quotient imposing commutativity. -/
private noncomputable def forgetRingTestIso (R : RingCat.{u}) :
    forget₂ CommRingCat RingCat ⋙ coyoneda.obj (op R) ≅ coyoneda.obj (op (commuteRing R)) :=
  NatIso.ofComponents (fun T => (commuteHomEquiv R T).toIso) (by
    intro T S f
    apply ConcreteCategory.hom_ext
    intro g
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective (swapProducts R) z
    change (commuteLift R S (g ≫ (forget₂ CommRingCat RingCat).map f)).hom
        (RingQuot.mkRingHom (swapProducts R) x) =
      f.hom ((commuteLift R T g).hom (RingQuot.mkRingHom (swapProducts R) x))
    rw [commuteLift_mk, commuteLift_mk]
    rfl)

/-- On any subcanonical site of schemes, global sections, viewed as rings, form a sheaf. -/
private theorem isSheaf_globalSectionsRing (J : GrothendieckTopology Scheme.{u})
    [J.Subcanonical] : Presheaf.IsSheaf J (Scheme.Γ ⋙ forget₂ CommRingCat RingCat) := by
  intro R
  exact Presieve.isSheaf_iso J
    (((Functor.whiskeringLeft _ _ _).obj Scheme.Γ).mapIso (forgetRingTestIso R)).symm
    (Scheme.isSheaf_globalSections J (commuteRing R))

/-- Global functions form a sheaf of rings on the small étale site. -/
theorem Scheme.isSheaf_smallEtale_globalSections (X : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology
      ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ (Scheme.Γ ⋙ forget₂ CommRingCat RingCat)) := by
  let J := Scheme.etaleTopology
  let : J.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le (K := Scheme.fppfTopology) (by
      apply Scheme.grothendieckTopology_monotone
      intro Y Z f hf
      let : Etale f := hf
      exact ⟨inferInstance, inferInstance⟩)
  have hOver : Presheaf.IsSheaf (J.over X)
      ((Over.forget X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat) :=
    (Over.forget X).op_comp_isSheaf_of_isSheaf _ _ (Scheme.Γ ⋙ forget₂ CommRingCat RingCat)
      (isSheaf_globalSectionsRing J)
  let I : X.Etale ⥤ Over X := Scheme.Etale.forget X
  have hcont : I.IsContinuous X.smallEtaleTopology (J.over X) := by
    change I.IsContinuous (I.restrictedTopology (J.over X)) (J.over X)
    apply Functor.isContinuous_of_coverPreserving
    · let : RepresentablyFlat I := by
        apply flat_of_preservesFiniteLimits
      exact compatiblePreservingOfFlat _ _
    · let : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
        ⟨fun f g hf hg ↦ @AlgebraicGeometry.Etale.etale_comp _ _ f _ g hf hg⟩
      let : I.LocallyCoverDense (J.over X) := Scheme.locallyCoverDense_of_le X
        (P := (@Etale : MorphismProperty Scheme.{u}))
        (Q := (@Etale : MorphismProperty Scheme.{u})) le_rfl
      exact Functor.coverPreserving_restrictedTopology _ _
  let := hcont
  have hSmall := I.op_comp_isSheaf_of_isSheaf X.smallEtaleTopology (J.over X)
    ((Over.forget X).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat) hOver
  exact hSmall

end AlgebraicGeometry

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

universe u

/-- For every scheme $X$, the presheaf of rings on the small étale site of $X$ that sends an étale
$X$-scheme $U$ to its ring of global sections $\Gamma(U, \mathcal{O}_U)$
(`etaleStructurePresheaf`) is a sheaf for the étale topology (`EtaleStructureSource`). -/
theorem classical_etale_structure_source (X : Scheme.{u}) : EtaleStructureSource X :=
  ⟨Scheme.isSheaf_smallEtale_globalSections X⟩
