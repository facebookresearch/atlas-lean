/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionDerivedDiagram
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Homotopy diagrams from raw normalized resolutions

An augmented simplicial diagram has its literal Moore diagram in the homotopy category.
Degreewise projectivity and an extra degeneracy after a conservative homology-preserving
functor supply projective resolutions of its points. Different diagrams may use detectors
with different target categories.

A map of point diagrams gives a natural comparison using native projective lifts.
The native uniqueness and composition homotopies prove its identity and composition laws.
An actual augmented map gives this same comparison through its literal Moore maps.
Isomorphic point diagrams therefore give isomorphic homotopy diagrams without a global
enough-projectives assumption or compatible chosen extra degeneracies.

The canonical chosen-resolution specialization uses HasProjectiveResolutions C.
Its comparison and the general point comparisons are independent of the detector, since
the raw normalized complex and its augmentation stay fixed.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology

universe uJ vJ uK vK uC vC uD vD uE vE uV vV

namespace AlgebraicTopology.NormalizedResolutionHomotopyDiagram

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- The diagram retains the actual normalized complexes and Moore chain maps, followed by
the native quotient to the homotopy category. It does not depend on a detector. -/
def homotopyDiagram (P : J ⥤ SimplicialObject.Augmented C) :
    J ⥤ HomotopyCategory C (ComplexShape.down ℕ) :=
  P ⋙ SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C ⋙
    HomotopyCategory.quotient C (ComplexShape.down ℕ)

/-- An actual augmented diagram map induces its native whiskered Moore comparison. -/
def homotopyDiagramMap {P Q : J ⥤ SimplicialObject.Augmented C} (η : P ⟶ Q) :
    homotopyDiagram P ⟶ homotopyDiagram Q :=
  Functor.whiskerRight η (SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C ⋙
    HomotopyCategory.quotient C (ComplexShape.down ℕ))

/-- A component is the homotopy class of the original Moore map. -/
@[simp]
theorem homotopyDiagramMap_app {P Q : J ⥤ SimplicialObject.Augmented C} (η : P ⟶ Q)
    (j : J) :
    (homotopyDiagramMap η).app j =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        ((normalizedMooreComplex C).map (η.app j).left) := rfl

variable
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (G : C ⥤ E) [G.Additive] [G.PreservesHomology] [G.ReflectsIsomorphisms]
  (P Q : J ⥤ SimplicialObject.Augmented C)
  (hP : ∀ j : J, ∀ n : ℕ,
    Projective ((P.obj j).left.obj (op (SimplexCategory.mk n))))
  (hQ : ∀ j : J, ∀ n : ℕ,
    Projective ((Q.obj j).left.obj (op (SimplexCategory.mk n))))
  (edP : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (P.obj j)))
  (edQ : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped G (Q.obj j)))

/-- A point-diagram map gives a natural comparison of the actual normalized diagrams.
Each component is a native projective lift; its naturality is earned up to homotopy. -/
def comparisonMap
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point) :
    homotopyDiagram P ⟶ homotopyDiagram Q where
  app j := (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
    (ProjectiveResolution.lift (f.app j)
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (edP j))
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        G (Q.obj j) (hQ j) (edQ j)))
  naturality {i j} a := by
    let Pi :=
      SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj i) (hP i) (edP i)
    let Pj :=
      SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (edP j)
    let Qi :=
      SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        G (Q.obj i) (hQ i) (edQ i)
    let Qj :=
      SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        G (Q.obj j) (hQ j) (edQ j)
    let p : Pi.complex ⟶ Pj.complex := (normalizedMooreComplex C).map (P.map a).left
    let q : Qi.complex ⟶ Qj.complex := (normalizedMooreComplex C).map (Q.map a).left
    let s : Pi.complex ⟶ Qi.complex := ProjectiveResolution.lift (f.app i) Pi Qi
    let t : Pj.complex ⟶ Qj.complex := ProjectiveResolution.lift (f.app j) Pj Qj
    have hp : p ≫ Pj.π = Pi.π ≫ (ChainComplex.single₀ C).map (P.map a).right :=
      NormalizedAugmentation.augmentation_naturality (P.map a)
    have hq : q ≫ Qj.π = Qi.π ≫ (ChainComplex.single₀ C).map (Q.map a).right :=
      NormalizedAugmentation.augmentation_naturality (Q.map a)
    have hs : s ≫ Qi.π = Pi.π ≫ (ChainComplex.single₀ C).map (f.app i) :=
      ProjectiveResolution.lift_commutes (f.app i) Pi Qi
    have ht : t ≫ Qj.π = Pj.π ≫ (ChainComplex.single₀ C).map (f.app j) :=
      ProjectiveResolution.lift_commutes (f.app j) Pj Qj
    have hf : (P.map a).right ≫ f.app j = f.app i ≫ (Q.map a).right :=
      f.naturality a
    have hpt : (p ≫ t) ≫ Qj.π =
        Pi.π ≫ (ChainComplex.single₀ C).map ((P.map a).right ≫ f.app j) := by
      rw [Category.assoc, ht, ← Category.assoc, hp, Category.assoc,
        ← (ChainComplex.single₀ C).map_comp]
    have hsq : (s ≫ q) ≫ Qj.π =
        Pi.π ≫ (ChainComplex.single₀ C).map ((P.map a).right ≫ f.app j) := by
      rw [Category.assoc, hq, ← Category.assoc, hs, Category.assoc,
        ← (ChainComplex.single₀ C).map_comp, ← hf]
    change (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map p ≫
        (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map t =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map s ≫
        (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map q
    rw [← (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map_comp,
      ← (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map_comp]
    exact HomotopyCategory.eq_of_homotopy _ _
      (ProjectiveResolution.liftHomotopy (P := Pi) (Q := Qj)
        ((P.map a).right ≫ f.app j) (p ≫ t) (s ≫ q) hpt hsq)

/-- The comparison component is the native lift of the actual point-map component. -/
@[simp]
theorem comparisonMap_app
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point) (j : J) :
    (comparisonMap F G P Q hP hQ edP edQ f).app j =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (f.app j)
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            F (P.obj j) (hP j) (edP j))
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            G (Q.obj j) (hQ j) (edQ j))) := rfl

/-- The identity point map induces the identity homotopy-diagram comparison. -/
@[simp]
theorem comparisonMap_id :
    comparisonMap F F P P hP hP edP edP (𝟙 (P ⋙ SimplicialObject.Augmented.point)) =
      𝟙 (homotopyDiagram P) := by
  ext j
  let R :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j)
  change (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
    (ProjectiveResolution.lift (𝟙 (P.obj j).right) R R) =
      𝟙 ((HomotopyCategory.quotient C (ComplexShape.down ℕ)).obj R.complex)
  rw [← (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map_id]
  exact HomotopyCategory.eq_of_homotopy _ _ (ProjectiveResolution.liftIdHomotopy _ R)

/-- Successive point comparisons compose through the native composition homotopy.
The three diagrams can use independent detector target categories. -/
theorem comparisonMap_comp
    {V : Type uV} [Category.{vV} V] [Abelian V]
    (H : C ⥤ V) [H.Additive] [H.PreservesHomology] [H.ReflectsIsomorphisms]
    (S : J ⥤ SimplicialObject.Augmented C)
    (hS : ∀ j : J, ∀ n : ℕ,
      Projective ((S.obj j).left.obj (op (SimplexCategory.mk n))))
    (edS : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped H (S.obj j)))
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point)
    (g : Q ⋙ SimplicialObject.Augmented.point ⟶ S ⋙ SimplicialObject.Augmented.point) :
    comparisonMap F H P S hP hS edP edS (f ≫ g) =
      comparisonMap F G P Q hP hQ edP edQ f ≫
        comparisonMap G H Q S hQ hS edQ edS g := by
  ext j
  let R₁ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j)
  let R₂ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      G (Q.obj j) (hQ j) (edQ j)
  let R₃ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      H (S.obj j) (hS j) (edS j)
  change (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift (f.app j ≫ g.app j) R₁ R₃) =
    (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (f.app j) R₁ R₂) ≫
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (g.app j) R₂ R₃)
  rw [← (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _
    (ProjectiveResolution.liftCompHomotopy (f.app j) (g.app j) R₁ R₂ R₃)

/-- An actual augmented diagram map has the same comparison as its literal Moore maps.
No compatibility of the independently chosen extra degeneracies is required. -/
theorem comparisonMap_eq_actual (η : P ⟶ Q) :
    comparisonMap F G P Q hP hQ edP edQ
        (Functor.whiskerRight η SimplicialObject.Augmented.point) =
      homotopyDiagramMap η := by
  ext j
  let R₁ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j)
  let R₂ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      G (Q.obj j) (hQ j) (edQ j)
  let a : R₁.complex ⟶ R₂.complex := (normalizedMooreComplex C).map (η.app j).left
  change (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
      (ProjectiveResolution.lift (η.app j).right R₁ R₂) =
    (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map a
  exact HomotopyCategory.eq_of_homotopy _ _
    (ProjectiveResolution.liftHomotopy (P := R₁) (Q := R₂) (η.app j).right
      (ProjectiveResolution.lift (η.app j).right R₁ R₂) a
      (ProjectiveResolution.lift_commutes (η.app j).right R₁ R₂)
      (NormalizedAugmentation.augmentation_naturality (η.app j)))

/-- Isomorphic point diagrams give isomorphic normalized homotopy diagrams, using only
their actual raw resolutions. No global supply of projective resolutions is required. -/
def comparisonIso
    (e : P ⋙ SimplicialObject.Augmented.point ≅ Q ⋙ SimplicialObject.Augmented.point) :
    homotopyDiagram P ≅ homotopyDiagram Q where
  hom := comparisonMap F G P Q hP hQ edP edQ e.hom
  inv := comparisonMap G F Q P hQ hP edQ edP e.inv
  hom_inv_id := by
    rw [← comparisonMap_comp F G P Q hP hQ edP edQ F P hP edP e.hom e.inv,
      e.hom_inv_id, comparisonMap_id]
  inv_hom_id := by
    rw [← comparisonMap_comp G F Q P hQ hP edQ edP G Q hQ edQ e.inv e.hom,
      e.inv_hom_id, comparisonMap_id]

/-- Forward components are the native lifts of the actual point isomorphism. -/
@[simp]
theorem comparisonIso_hom_app
    (e : P ⋙ SimplicialObject.Augmented.point ≅ Q ⋙ SimplicialObject.Augmented.point) (j : J) :
    (comparisonIso F G P Q hP hQ edP edQ e).hom.app j =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (e.hom.app j)
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            F (P.obj j) (hP j) (edP j))
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            G (Q.obj j) (hQ j) (edQ j))) := rfl

/-- Inverse components are the native lifts of the inverse point isomorphism. -/
@[simp]
theorem comparisonIso_inv_app
    (e : P ⋙ SimplicialObject.Augmented.point ≅ Q ⋙ SimplicialObject.Augmented.point) (j : J) :
    (comparisonIso F G P Q hP hQ edP edQ e).inv.app j =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (e.inv.app j)
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            G (Q.obj j) (hQ j) (edQ j))
          (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
            F (P.obj j) (hP j) (edP j))) := rfl

/-- If an actual augmented map is an isomorphism on points, the constructed comparison
uses its literal Moore maps in the forward direction. -/
theorem comparisonIso_hom_eq_actual (η : P ⟶ Q)
    [IsIso (Functor.whiskerRight η SimplicialObject.Augmented.point)] :
    (comparisonIso F G P Q hP hQ edP edQ
      (asIso (Functor.whiskerRight η SimplicialObject.Augmented.point))).hom =
      homotopyDiagramMap η :=
  comparisonMap_eq_actual F G P Q hP hQ edP edQ η

/-- Reindexing retains the original comparison maps and raw resolution data. -/
@[simp]
theorem comparisonMap_precomp {K : Type uK} [Category.{vK} K] (T : K ⥤ J)
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point) :
    comparisonMap F G (T ⋙ P) (T ⋙ Q) (fun k => hP (T.obj k))
        (fun k => hQ (T.obj k)) (fun k => edP (T.obj k)) (fun k => edQ (T.obj k))
        (Functor.whiskerLeft T f) =
      Functor.whiskerLeft T (comparisonMap F G P Q hP hQ edP edQ f) := rfl

/-- The raw normalized resolution is unchanged when its conservative detector changes.
The complex and augmentation are identical; the remaining fields are propositions. -/
theorem resolution_detector_independent
    (A : SimplicialObject.Augmented C)
    (hA : ∀ n : ℕ, Projective (A.left.obj (op (SimplexCategory.mk n))))
    (edF : SimplicialObject.Augmented.ExtraDegeneracy (NormalizedAugmentation.mapped F A))
    (edG : SimplicialObject.Augmented.ExtraDegeneracy (NormalizedAugmentation.mapped G A)) :
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F A hA edF =
      SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy G A hA edG :=
  rfl

/-- Switching both independently supplied detectors leaves the entire comparison map
unchanged, even when the detector codomains differ. No detector isomorphism is supplied. -/
theorem comparisonMap_detector_independent
    (edGP : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped G (P.obj j)))
    (edFQ : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped F (Q.obj j)))
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point) :
    comparisonMap F G P Q hP hQ edP edQ f =
      comparisonMap G F P Q hP hQ edGP edFQ f := rfl

section Chosen

variable [HasProjectiveResolutions C]

/-- The canonical chosen-resolution diagram is naturally isomorphic to the literal
normalized diagram. This specialization uses Mathlib's existing structural assumption. -/
def chosenIso :
    P ⋙ SimplicialObject.Augmented.point ⋙ projectiveResolutions C ≅ homotopyDiagram P :=
  NatIso.ofComponents
    (fun j => (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j)).iso)
    (fun {i j} a => ProjectiveResolution.iso_hom_naturality (P.map a).right
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj i) (hP i) (edP i))
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (edP j))
      ((normalizedMooreComplex C).map (P.map a).left)
      (NormalizedResolutionDerivedDiagram.augmentation_map_zero (P.map a)))

/-- A chosen comparison component is the native projective-resolution comparison. -/
@[simp]
theorem chosenIso_app (j : J) :
    (chosenIso F P hP edP).app j =
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
        F (P.obj j) (hP j) (edP j)).iso := rfl

/-- The chosen comparison pulls back along any reindexing functor. -/
@[simp]
theorem chosenIso_precomp {K : Type uK} [Category.{vK} K] (T : K ⥤ J) :
    chosenIso F (T ⋙ P) (fun k => hP (T.obj k)) (fun k => edP (T.obj k)) =
      Functor.isoWhiskerLeft T (chosenIso F P hP edP) := rfl

/-- Chosen-resolution naturality holds for actual augmented diagram maps, even when their
source and target resolutions were detected in different categories. -/
theorem chosenIso_diagram_naturality (η : P ⟶ Q) :
    Functor.whiskerRight (Functor.whiskerRight η SimplicialObject.Augmented.point)
        (projectiveResolutions C) ≫ (chosenIso G Q hQ edQ).hom =
      (chosenIso F P hP edP).hom ≫ homotopyDiagramMap η := by
  ext j
  exact ProjectiveResolution.iso_hom_naturality (η.app j).right
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j))
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      G (Q.obj j) (hQ j) (edQ j))
    ((normalizedMooreComplex C).map (η.app j).left)
    (NormalizedResolutionDerivedDiagram.augmentation_map_zero (η.app j))

/-- The chosen diagram comparison is independent of the actual conservative detector,
including its target category and its independently chosen extra-degeneracy data. -/
theorem chosenIso_detector_independent
    (edG : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
      (NormalizedAugmentation.mapped G (P.obj j))) :
    chosenIso F P hP edP = chosenIso G P hP edG := rfl

/-- The comparison of actual raw resolution diagrams agrees with passage through
Mathlib's chosen resolutions. Its augmentation square is earned from the native lift. -/
theorem comparisonMap_eq_chosen
    (f : P ⋙ SimplicialObject.Augmented.point ⟶ Q ⋙ SimplicialObject.Augmented.point) :
    comparisonMap F G P Q hP hQ edP edQ f =
      (chosenIso F P hP edP).inv ≫
        Functor.whiskerRight f (projectiveResolutions C) ≫ (chosenIso G Q hQ edQ).hom := by
  ext j
  let R₁ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      F (P.obj j) (hP j) (edP j)
  let R₂ :=
    SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy
      G (Q.obj j) (hQ j) (edQ j)
  let a : R₁.complex ⟶ R₂.complex := ProjectiveResolution.lift (f.app j) R₁ R₂
  have hπ : a ≫ R₂.π = R₁.π ≫ (ChainComplex.single₀ C).map (f.app j) :=
    ProjectiveResolution.lift_commutes (f.app j) R₁ R₂
  have hπ₀ : a.f 0 ≫ R₂.π.f 0 = R₁.π.f 0 ≫ f.app j := by
    have h := congrArg
      (fun g : R₁.complex ⟶ (ChainComplex.single₀ C).obj (Q.obj j).right => g.f 0) hπ
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using! h
  have hn := ProjectiveResolution.iso_hom_naturality (f.app j) R₁ R₂ a hπ₀
  change (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map a =
    R₁.iso.inv ≫ ((projectiveResolutions C).map (f.app j) ≫ R₂.iso.hom)
  symm
  rw [hn, Iso.inv_hom_id_assoc]

end Chosen

end AlgebraicTopology.NormalizedResolutionHomotopyDiagram

end
