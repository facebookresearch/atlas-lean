/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionComparison
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Normalized augmentation under an actual coefficient-functor isomorphism

A natural isomorphism F ≅ G gives an isomorphism of the actual transported augmented
diagrams. Native extra-degeneracy transport supplies the section and operator conjugacy
formulas. Normalization retains the diagram isomorphism and the augmentation square.
For the conservative-functor resolution factories, the original object P in C is fixed:
their C-complex and C-augmentation are the canonical normalization and augmentation of P.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe uC vC uD vD

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {F G H : C ⥤ D}

/-- The actual isomorphism of augmented diagrams induced by a coefficient-functor iso. -/
def mappedFunctorIso (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    ((whiskering C D).obj F).obj P ≅ ((whiskering C D).obj G).obj P :=
  ((whiskering C D).mapIso e).app P

/-- The point component is the original natural-isomorphism component. -/
@[simp]
theorem mappedFunctorIso_hom_right (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    (mappedFunctorIso e P).hom.right = e.hom.app P.right := rfl

/-- Every left-diagram component is the original natural-isomorphism component. -/
@[simp]
theorem mappedFunctorIso_hom_left_app (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (Δ : SimplexCategoryᵒᵖ) :
    (mappedFunctorIso e P).hom.left.app Δ = e.hom.app (P.left.obj Δ) := rfl

/-- The inverse point component retains the actual inverse natural transformation. -/
@[simp]
theorem mappedFunctorIso_inv_right (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    (mappedFunctorIso e P).inv.right = e.inv.app P.right := rfl

/-- Every inverse diagram component is the actual inverse natural transformation. -/
@[simp]
theorem mappedFunctorIso_inv_left_app (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (Δ : SimplexCategoryᵒᵖ) :
    (mappedFunctorIso e P).inv.left.app Δ = e.inv.app (P.left.obj Δ) := rfl

/-- Functor-iso transport is natural in actual augmented maps. -/
@[reassoc]
theorem mappedFunctorIso_naturality (e : F ≅ G) {P Q : SimplicialObject.Augmented C}
    (f : P ⟶ Q) :
    ((whiskering C D).obj F).map f ≫ (mappedFunctorIso e Q).hom =
      (mappedFunctorIso e P).hom ≫ ((whiskering C D).obj G).map f :=
  ((whiskering C D).mapIso e).hom.naturality f

/-- The native extra degeneracy is transported along the actual augmented-diagram iso. -/
def transportedExtraDegeneracy (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) :
    ExtraDegeneracy (((whiskering C D).obj G).obj P) :=
  ExtraDegeneracy.ofIso (mappedFunctorIso e P) ed

/-- The section is conjugated by the actual point and degree-zero isomorphisms. -/
theorem transportedExtraDegeneracy_s' (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) :
    (transportedExtraDegeneracy e P ed).s' =
      e.inv.app P.right ≫ ed.s' ≫ e.hom.app (P.left.obj (op ⦋0⦌)) := rfl

/-- Each operator is conjugated by the actual source and target degree components. -/
theorem transportedExtraDegeneracy_s (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) (n : ℕ) :
    (transportedExtraDegeneracy e P ed).s n =
      e.inv.app (P.left.obj (op ⦋n⦌)) ≫ ed.s n ≫ e.hom.app (P.left.obj (op ⦋n + 1⦌)) := rfl

/-- The transported section satisfies its actual comparison square. -/
@[reassoc]
theorem transportedExtraDegeneracy_section_square (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) :
    e.hom.app P.right ≫ (transportedExtraDegeneracy e P ed).s' =
      ed.s' ≫ e.hom.app (P.left.obj (op ⦋0⦌)) := by
  let E := mappedFunctorIso e P
  let a := point.mapIso E
  let b := (drop.mapIso E).app (op ⦋0⦌)
  change a.hom ≫ (a.inv ≫ (ed.s' ≫ b.hom)) = ed.s' ≫ b.hom
  calc
    _ = (a.hom ≫ a.inv) ≫ (ed.s' ≫ b.hom) := (Category.assoc _ _ _).symm
    _ = _ := by rw [a.hom_inv_id, Category.id_comp]

/-- Every transported operator satisfies its actual comparison square. -/
@[reassoc]
theorem transportedExtraDegeneracy_operator_square (e : F ≅ G) (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) (n : ℕ) :
    e.hom.app (P.left.obj (op ⦋n⦌)) ≫ (transportedExtraDegeneracy e P ed).s n =
      ed.s n ≫ e.hom.app (P.left.obj (op ⦋n + 1⦌)) := by
  let E := mappedFunctorIso e P
  let a := (drop.mapIso E).app (op ⦋n⦌)
  let b := (drop.mapIso E).app (op ⦋n + 1⦌)
  change a.hom ≫ (a.inv ≫ (ed.s n ≫ b.hom)) = ed.s n ≫ b.hom
  calc
    _ = (a.hom ≫ a.inv) ≫ (ed.s n ≫ b.hom) := (Category.assoc _ _ _).symm
    _ = _ := by rw [a.hom_inv_id, Category.id_comp]

/-- Identity transport retains the original extra-degeneracy data. -/
@[simp]
theorem transportedExtraDegeneracy_refl (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) :
    transportedExtraDegeneracy (Iso.refl F) P ed = ed := by
  apply ExtraDegeneracy.ext
  · let A := ((whiskering C D).obj F).obj P
    change (𝟙 A.right) ≫ (ed.s' ≫ 𝟙 (A.left.obj (op ⦋0⦌))) = ed.s'
    exact (Category.id_comp _).trans (Category.comp_id ed.s')
  · funext n
    let A := ((whiskering C D).obj F).obj P
    change (𝟙 (A.left.obj (op ⦋n⦌))) ≫ (ed.s n ≫ 𝟙 (A.left.obj (op ⦋n + 1⦌))) = ed.s n
    exact (Category.id_comp _).trans (Category.comp_id (ed.s n))

/-- Successive transports retain the canonical composition of natural isomorphisms. -/
theorem transportedExtraDegeneracy_trans (e : F ≅ G) (e' : G ≅ H)
    (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (((whiskering C D).obj F).obj P)) :
    transportedExtraDegeneracy (e ≪≫ e') P ed =
      transportedExtraDegeneracy e' P (transportedExtraDegeneracy e P ed) := by
  apply ExtraDegeneracy.ext
  · let E := mappedFunctorIso e P
    let E' := mappedFunctorIso e' P
    let a := point.mapIso E
    let a' := point.mapIso E'
    let b := (drop.mapIso E).app (op ⦋0⦌)
    let b' := (drop.mapIso E').app (op ⦋0⦌)
    change (a'.inv ≫ a.inv) ≫ (ed.s' ≫ (b.hom ≫ b'.hom)) =
      a'.inv ≫ ((a.inv ≫ (ed.s' ≫ b.hom)) ≫ b'.hom)
    simp only [Category.assoc]
  · funext n
    let E := mappedFunctorIso e P
    let E' := mappedFunctorIso e' P
    let a := (drop.mapIso E).app (op ⦋n⦌)
    let a' := (drop.mapIso E').app (op ⦋n⦌)
    let b := (drop.mapIso E).app (op ⦋n + 1⦌)
    let b' := (drop.mapIso E').app (op ⦋n + 1⦌)
    change (a'.inv ≫ a.inv) ≫ (ed.s n ≫ (b.hom ≫ b'.hom)) =
      a'.inv ≫ ((a.inv ≫ (ed.s n ≫ b.hom)) ≫ b'.hom)
    simp only [Category.assoc]

section Normalization

variable [Abelian D]

/-- Normalization of the actual transported diagram iso. -/
def mappedNormalizedIso (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    (normalizedMooreComplex D).obj (((whiskering C D).obj F).obj P).left ≅
      (normalizedMooreComplex D).obj (((whiskering C D).obj G).obj P).left :=
  (normalizedMooreComplex D).mapIso ((drop.mapIso (mappedFunctorIso e P)))

/-- The normalized iso intertwines the actual transported augmentations. -/
@[reassoc]
theorem mappedNormalizedIso_augmentation (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    (mappedNormalizedIso e P).hom ≫
        NormalizedAugmentation.augmentation (((whiskering C D).obj G).obj P) =
      NormalizedAugmentation.augmentation (((whiskering C D).obj F).obj P) ≫
        (ChainComplex.single₀ D).map (e.hom.app P.right) :=
  NormalizedAugmentation.augmentation_naturality (mappedFunctorIso e P).hom

/-- The normalized coefficient change and actual point change form an iso of arrows. -/
def mappedAugmentationArrowIso (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    Arrow.mk (NormalizedAugmentation.augmentation (((whiskering C D).obj F).obj P)) ≅
      Arrow.mk (NormalizedAugmentation.augmentation (((whiskering C D).obj G).obj P)) :=
  Arrow.isoMk' _ _ (mappedNormalizedIso e P) ((ChainComplex.single₀ D).mapIso (e.app P.right))
    (mappedNormalizedIso_augmentation e P)

/-- An actual coefficient-functor iso preserves and reflects the normalized augmentation
condition on this fixed original augmented object. -/
theorem mappedAugmentation_quasiIso_iff (e : F ≅ G) (P : SimplicialObject.Augmented C) :
    QuasiIso (NormalizedAugmentation.augmentation (((whiskering C D).obj F).obj P)) ↔
      QuasiIso (NormalizedAugmentation.augmentation (((whiskering C D).obj G).obj P)) :=
  quasiIso_iff_of_arrow_mk_iso _ _ (mappedAugmentationArrowIso e P)

end Normalization

section OriginalCategoryFactory

variable [Abelian C] [Abelian D] [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  [G.Additive] [G.PreservesHomology] [G.ReflectsIsomorphisms]
  (e : F ≅ G) (P : SimplicialObject.Augmented C)
  (hP : ∀ n : ℕ, Projective (P.left.obj (op ⦋n⦌)))
  (ed : ExtraDegeneracy (NormalizedAugmentation.mapped F P))

/-- Changing the conservative detector by an actual natural iso keeps the original
C-normalized complex, with transported extra-degeneracy data after the new detector. -/
def changeFunctorComplexIso :
    (normalizedProjectiveResolutionOfExtraDegeneracy F P hP ed).complex ≅
      (normalizedProjectiveResolutionOfExtraDegeneracy G P hP
        (transportedExtraDegeneracy e P ed)).complex := Iso.refl _

/-- This comparison is the actual identity on the original C-normalized complex. -/
@[simp]
theorem changeFunctorComplexIso_hom : (changeFunctorComplexIso e P hP ed).hom = 𝟙 _ := rfl

/-- Both original-C factories retain the same canonical augmentation of P. -/
@[reassoc]
theorem changeFunctorComplexIso_comp_π :
    (changeFunctorComplexIso e P hP ed).hom ≫
        (normalizedProjectiveResolutionOfExtraDegeneracy G P hP
          (transportedExtraDegeneracy e P ed)).π =
      (normalizedProjectiveResolutionOfExtraDegeneracy F P hP ed).π := by
  change 𝟙 _ ≫ NormalizedAugmentation.augmentation P = NormalizedAugmentation.augmentation P
  exact Category.id_comp _

/-- The literal detector-change comparison is homotopic to the native projective lift
of the identity point map. Its augmentation square is earned internally. -/
def changeFunctorLiftHomotopy :
    _root_.Homotopy (changeFunctorComplexIso e P hP ed).hom
      (ProjectiveResolution.lift (𝟙 P.right)
        (normalizedProjectiveResolutionOfExtraDegeneracy F P hP ed)
        (normalizedProjectiveResolutionOfExtraDegeneracy G P hP
          (transportedExtraDegeneracy e P ed))) := by
  apply ProjectiveResolution.liftHomotopy (𝟙 P.right)
  · simpa only [(ChainComplex.single₀ C).map_id, Category.comp_id] using
      changeFunctorComplexIso_comp_π e P hP ed
  · exact ProjectiveResolution.lift_commutes _ _ _

end OriginalCategoryFactory

end CategoryTheory.SimplicialObject.Augmented

end
