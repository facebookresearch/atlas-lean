/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionChoiceBar
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedComonadComparison
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionChangeFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# One-sided normalized resolution transport between actual adjunction choices

The actual bar iso transports raw projectivity and the native extra degeneracy after a
detector functor. Thus a projective resolution for one independently supplied adjunction
earns the projective resolution for the other. The comparison keeps the literal normalized
map, its augmentation, and homology of each additive coefficient-mapped complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe uC vC uD vD uE vE uA vA uJ vJ

namespace CategoryTheory.Adjunction.ComonadChoice

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L₀ L₁ : D ⥤ C} {R₀ R₁ : C ⥤ D}
  (a : L₀ ⊣ R₀) (b : L₁ ⊣ R₁) (r : R₀ ≅ R₁) (M : C)

/-- The actual coefficient-degree iso between the raw bar terms. -/
def rawTermIso (n : ℕ) :
    (Comonad.resolutionAugmented a.toComonad M).left.obj (op ⦋n⦌) ≅
      (Comonad.resolutionAugmented b.toComonad M).left.obj (op ⦋n⦌) :=
  (SimplicialObject.Augmented.drop.mapIso (barIso a b r M)).app (op ⦋n⦌)

/-- Raw target projectivity is earned from source projectivity and the actual degree iso. -/
theorem targetRawProjective (n : ℕ)
    (h : Projective ((Comonad.resolutionAugmented a.toComonad M).left.obj (op ⦋n⦌))) :
    Projective ((Comonad.resolutionAugmented b.toComonad M).left.obj (op ⦋n⦌)) :=
  Projective.of_iso (rawTermIso a b r M n) h

section ExtraDegeneracy

variable {E : Type uE} [Category.{vE} E] (F : C ⥤ E)

/-- The existing augmented whiskering functor maps the actual bar iso under F. -/
def mappedBarIso :
    ((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M) ≅
      ((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented b.toComonad M) :=
  ((SimplicialObject.Augmented.whiskering C E).obj F).mapIso (barIso a b r M)

/-- A native source extra degeneracy transports along the actual F-mapped bar iso. -/
def targetExtraDegeneracy
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M))) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented b.toComonad M)) :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso (mappedBarIso a b r M F) ed

/-- The transported section is the actual point/degree conjugacy of the native constructor. -/
theorem targetExtraDegeneracy_s'
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M))) :
    (targetExtraDegeneracy a b r M F ed).s' =
      (SimplicialObject.Augmented.point.mapIso (mappedBarIso a b r M F)).inv ≫ ed.s' ≫
        (SimplicialObject.Augmented.drop.mapIso (mappedBarIso a b r M F)).hom.app (op ⦋0⦌) :=
  rfl

/-- Every transported operator retains the actual native source and target degree maps. -/
theorem targetExtraDegeneracy_s
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M))) (n : ℕ) :
    (targetExtraDegeneracy a b r M F ed).s n =
      (SimplicialObject.Augmented.drop.mapIso (mappedBarIso a b r M F)).inv.app (op ⦋n⦌) ≫
        ed.s n ≫
          (SimplicialObject.Augmented.drop.mapIso (mappedBarIso a b r M F)).hom.app (op ⦋n + 1⦌) :=
  rfl

end ExtraDegeneracy

section DetectorInterchange

variable {E : Type uE} [Category.{vE} E] {F F' : C ⥤ E}

/-- Native extra-degeneracy transport composes along the actual augmented isomorphisms. -/
theorem extraDegeneracy_ofIso_comp {P Q T : SimplicialObject.Augmented E}
    (e : P ≅ Q) (e' : Q ≅ T) (ed : P.ExtraDegeneracy) :
    SimplicialObject.Augmented.ExtraDegeneracy.ofIso (e ≪≫ e') ed =
      SimplicialObject.Augmented.ExtraDegeneracy.ofIso e'
        (SimplicialObject.Augmented.ExtraDegeneracy.ofIso e ed) := by
  apply SimplicialObject.Augmented.ExtraDegeneracy.ext
  · change (SimplicialObject.Augmented.point.map (e'.inv ≫ e.inv)) ≫ ed.s' ≫
      (SimplicialObject.Augmented.drop.map (e.hom ≫ e'.hom)).app (op ⦋0⦌) =
      (SimplicialObject.Augmented.point.map e'.inv) ≫
        ((SimplicialObject.Augmented.point.map e.inv) ≫ ed.s' ≫
          (SimplicialObject.Augmented.drop.map e.hom).app (op ⦋0⦌)) ≫
        (SimplicialObject.Augmented.drop.map e'.hom).app (op ⦋0⦌)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  · funext n
    change (SimplicialObject.Augmented.drop.map (e'.inv ≫ e.inv)).app (op ⦋n⦌) ≫ ed.s n ≫
      (SimplicialObject.Augmented.drop.map (e.hom ≫ e'.hom)).app (op ⦋n + 1⦌) =
      (SimplicialObject.Augmented.drop.map e'.inv).app (op ⦋n⦌) ≫
        ((SimplicialObject.Augmented.drop.map e.inv).app (op ⦋n⦌) ≫ ed.s n ≫
          (SimplicialObject.Augmented.drop.map e.hom).app (op ⦋n + 1⦌)) ≫
        (SimplicialObject.Augmented.drop.map e'.hom).app (op ⦋n + 1⦌)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- Actual detector and augmented-bar isomorphisms commute through native whiskering. -/
theorem mappedBarIso_detector (e : F ≅ F') :
    mappedBarIso a b r M F ≪≫
        SimplicialObject.Augmented.mappedFunctorIso e (Comonad.resolutionAugmented b.toComonad M) =
      SimplicialObject.Augmented.mappedFunctorIso e
          (Comonad.resolutionAugmented a.toComonad M) ≪≫ mappedBarIso a b r M F' := by
  apply Iso.ext
  exact ((SimplicialObject.Augmented.whiskering C E).mapIso e).hom.naturality
    (barIso a b r M).hom

/-- Transporting first the bar and then the detector gives the same native extra degeneracy. -/
theorem targetExtraDegeneracy_detector (e : F ≅ F')
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M))) :
    SimplicialObject.Augmented.transportedExtraDegeneracy e
        (Comonad.resolutionAugmented b.toComonad M) (targetExtraDegeneracy a b r M F ed) =
      targetExtraDegeneracy a b r M F'
        (SimplicialObject.Augmented.transportedExtraDegeneracy e
          (Comonad.resolutionAugmented a.toComonad M) ed) := by
  change SimplicialObject.Augmented.ExtraDegeneracy.ofIso
      (SimplicialObject.Augmented.mappedFunctorIso e
        (Comonad.resolutionAugmented b.toComonad M))
      (SimplicialObject.Augmented.ExtraDegeneracy.ofIso (mappedBarIso a b r M F) ed) =
    SimplicialObject.Augmented.ExtraDegeneracy.ofIso (mappedBarIso a b r M F')
      (SimplicialObject.Augmented.ExtraDegeneracy.ofIso
        (SimplicialObject.Augmented.mappedFunctorIso e
          (Comonad.resolutionAugmented a.toComonad M)) ed)
  calc
    _ = SimplicialObject.Augmented.ExtraDegeneracy.ofIso
        (mappedBarIso a b r M F ≪≫ SimplicialObject.Augmented.mappedFunctorIso e
          (Comonad.resolutionAugmented b.toComonad M)) ed :=
      (extraDegeneracy_ofIso_comp _ _ ed).symm
    _ = SimplicialObject.Augmented.ExtraDegeneracy.ofIso
        (SimplicialObject.Augmented.mappedFunctorIso e
          (Comonad.resolutionAugmented a.toComonad M) ≪≫ mappedBarIso a b r M F') ed :=
      congrArg (fun i => SimplicialObject.Augmented.ExtraDegeneracy.ofIso i ed)
        (mappedBarIso_detector a b r M e)
    _ = _ := extraDegeneracy_ofIso_comp _ _ ed

section Composition

variable {L₂ : D ⥤ C} {R₂ : C ⥤ D} (d : L₂ ⊣ R₂) (s : R₁ ≅ R₂)

/-- The actual F-mapped bar isomorphisms retain independent-adjunction comparison composition. -/
theorem mappedBarIso_comp (F : C ⥤ E) :
    mappedBarIso a b r M F ≪≫ mappedBarIso b d s M F =
      mappedBarIso a d (r ≪≫ s) M F := by
  apply Iso.ext
  change ((SimplicialObject.Augmented.whiskering C E).obj F).map (barIso a b r M).hom ≫
      ((SimplicialObject.Augmented.whiskering C E).obj F).map (barIso b d s M).hom = _
  rw [← Functor.map_comp]
  exact congrArg ((SimplicialObject.Augmented.whiskering C E).obj F).map
    (congrArg Iso.hom (barIso_comp a b r d s M))

/-- The actual extra-degeneracy transports retain the same comparison composition. -/
theorem targetExtraDegeneracy_comp (F : C ⥤ E)
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C E).obj F).obj
        (Comonad.resolutionAugmented a.toComonad M))) :
    targetExtraDegeneracy a d (r ≪≫ s) M F ed =
      targetExtraDegeneracy b d s M F (targetExtraDegeneracy a b r M F ed) := by
  change SimplicialObject.Augmented.ExtraDegeneracy.ofIso
      (mappedBarIso a d (r ≪≫ s) M F) ed =
    SimplicialObject.Augmented.ExtraDegeneracy.ofIso (mappedBarIso b d s M F)
      (SimplicialObject.Augmented.ExtraDegeneracy.ofIso (mappedBarIso a b r M F) ed)
  exact (congrArg (fun e => SimplicialObject.Augmented.ExtraDegeneracy.ofIso e ed)
    (mappedBarIso_comp a b r M d s F).symm).trans (extraDegeneracy_ofIso_comp _ _ ed)

end Composition

end DetectorInterchange

section Normalization

variable [Abelian C]

/-- The actual normalized iso between the independently supplied adjunction bars. -/
def normalizedIso :
    NormalizedAugmentation.complex (Comonad.resolutionAugmented a.toComonad M) ≅
      NormalizedAugmentation.complex (Comonad.resolutionAugmented b.toComonad M) :=
  Comonad.normalizedResolutionIso (iso a b r) M

/-- The normalized forward map is exactly the Moore map of the actual augmented bar map. -/
@[simp]
theorem normalizedIso_hom : (normalizedIso a b r M).hom =
    (normalizedMooreComplex C).map (barIso a b r M).hom.left := rfl

/-- The actual normalized comparison preserves the canonical augmentation point map. -/
@[reassoc]
theorem normalizedIso_augmentation :
    (normalizedIso a b r M).hom ≫
        NormalizedAugmentation.augmentation (Comonad.resolutionAugmented b.toComonad M) =
      NormalizedAugmentation.augmentation (Comonad.resolutionAugmented a.toComonad M) := by
  have h := Comonad.normalizedResolutionIso_augmentation (iso a b r) M
  simpa only [barIso_hom_right, Comonad.resolutionChange_right,
    Functor.map_id, Category.comp_id] using h

/-- The actual normalized comparison commutes with every coefficient-object map. -/
@[reassoc]
theorem normalizedIso_naturality {N : C} (f : M ⟶ N) :
    (normalizedIso a b r M).hom ≫
        (normalizedMooreComplex C).map (Comonad.resolutionHom b.toComonad f).left =
      (normalizedMooreComplex C).map (Comonad.resolutionHom a.toComonad f).left ≫
        (normalizedIso a b r N).hom :=
  Comonad.normalizedResolutionIso_naturality (iso a b r) f

section Composition

variable {L₂ : D ⥤ C} {R₂ : C ⥤ D} (d : L₂ ⊣ R₂) (s : R₁ ≅ R₂)

/-- Actual normalized isomorphisms retain independent-adjunction comparison composition. -/
theorem normalizedIso_comp :
    normalizedIso a b r M ≪≫ normalizedIso b d s M = normalizedIso a d (r ≪≫ s) M :=
  (Comonad.normalizedResolutionIso_trans (iso a b r) (iso b d s) M).symm.trans
    (congrArg (fun e => Comonad.normalizedResolutionIso e M) (iso_comp a b d r s))

end Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ E) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (h : ∀ n : ℕ,
    Projective ((Comonad.resolutionAugmented a.toComonad M).left.obj (op ⦋n⦌)))
  (ed : SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (Comonad.resolutionAugmented a.toComonad M)))

/-- The target projective resolution is earned from the one source resolution's raw data. -/
def targetResolution : ProjectiveResolution M :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
    (Comonad.resolutionAugmented b.toComonad M) (fun n => targetRawProjective a b r M n (h n))
      (targetExtraDegeneracy a b r M F ed)

/-- The earned target complex is the literal normalized target bar. -/
@[simp]
theorem targetResolution_complex : (targetResolution a b r M F h ed).complex =
    NormalizedAugmentation.complex (Comonad.resolutionAugmented b.toComonad M) :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy_complex
    F _ _ _

/-- Its augmentation remains the actual native target normalized augmentation. -/
@[simp]
theorem targetResolution_π : (targetResolution a b r M F h ed).π =
    NormalizedAugmentation.augmentation (Comonad.resolutionAugmented b.toComonad M) :=
  SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy_π F _ _ _

section DetectorResolution

variable {F' : C ⥤ E} [F'.Additive] [F'.PreservesHomology] [F'.ReflectsIsomorphisms]
  (e : F ≅ F')

/-- The target C-complex stays literal under actual detector transport. -/
theorem targetResolution_detector_complex :
    (targetResolution a b r M F h ed).complex =
      (targetResolution a b r M F' h
        (SimplicialObject.Augmented.transportedExtraDegeneracy e
          (Comonad.resolutionAugmented a.toComonad M) ed)).complex := by
  exact (targetResolution_complex a b r M F h ed).trans
    (targetResolution_complex a b r M F' h
      (SimplicialObject.Augmented.transportedExtraDegeneracy e
        (Comonad.resolutionAugmented a.toComonad M) ed)).symm

/-- The target C-augmentation stays the same actual map under detector transport. -/
theorem targetResolution_detector_π :
    (targetResolution a b r M F h ed).π =
      (targetResolution a b r M F' h
        (SimplicialObject.Augmented.transportedExtraDegeneracy e
          (Comonad.resolutionAugmented a.toComonad M) ed)).π := by
  exact (targetResolution_π a b r M F h ed).trans
    (targetResolution_π a b r M F' h
      (SimplicialObject.Augmented.transportedExtraDegeneracy e
        (Comonad.resolutionAugmented a.toComonad M) ed)).symm

end DetectorResolution

/-- The actual comparison preserves the two constructed projective augmentations. -/
@[reassoc]
theorem normalizedIso_projective_π :
    (normalizedIso a b r M).hom ≫ (targetResolution a b r M F h ed).π =
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (Comonad.resolutionAugmented a.toComonad M) h ed).π :=
  normalizedIso_augmentation a b r M

/-- The actual projective comparison equation in degree zero retains the original identity point. -/
@[reassoc]
theorem normalizedIso_projective_π_zero :
    (normalizedIso a b r M).hom.f 0 ≫ (targetResolution a b r M F h ed).π.f 0 =
      (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (Comonad.resolutionAugmented a.toComonad M) h ed).π.f 0 ≫ 𝟙 M := by
  let P := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
    (Comonad.resolutionAugmented a.toComonad M) h ed
  let Q := targetResolution a b r M F h ed
  have hz := congrArg (fun f : P.complex ⟶ (ChainComplex.single₀ C).obj M => f.f 0)
    (normalizedIso_projective_π a b r M F h ed)
  exact (HomologicalComplex.comp_f (normalizedIso a b r M).hom Q.π 0).symm.trans
    (hz.trans (Category.comp_id (P.π.f 0)).symm)

/-- The actual comparison is homotopic to the native projective lift of the identity point. -/
def normalizedIsoLiftHomotopy :
    _root_.Homotopy (normalizedIso a b r M).hom
      (ProjectiveResolution.lift (𝟙 M)
        (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
          (Comonad.resolutionAugmented a.toComonad M) h ed)
        (targetResolution a b r M F h ed)) := by
  simpa only [Comonad.resolutionChange_right] using
    Comonad.normalizedResolutionChangeLiftHomotopy F (iso a b r).hom M h
      (fun n => targetRawProjective a b r M n (h n)) ed (targetExtraDegeneracy a b r M F ed)

/-- Any additive coefficient functor keeps the comparison on the literal mapped complexes. -/
def coefficientHomologyIso
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (n : ℕ) :
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (NormalizedAugmentation.complex (Comonad.resolutionAugmented a.toComonad M))).homology n ≅
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (targetResolution a b r M F h ed).complex).homology n :=
  Comonad.mappedNormalizedResolutionHomologyIso K (iso a b r) M n

/-- The coefficient homology comparison has the actual mapped normalized bar map as its hom. -/
@[simp]
theorem coefficientHomologyIso_hom
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (n : ℕ) :
    (coefficientHomologyIso a b r M F h ed K n).hom =
      HomologicalComplex.homologyMap
        ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedIso a b r M).hom) n :=
  rfl

section DerivedComputation

variable [HasProjectiveResolutions C]
  {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive]

/-- One source adjunction resolution computes the derived functor on the actual target bar. -/
def derivedIso (n : ℕ) : (K.leftDerived n).obj M ≅
    ((K.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (targetResolution a b r M F h ed).complex).homology n :=
  (targetResolution a b r M F h ed).isoLeftDerivedObj K n

/-- Native derived computation is preserved by the actual normalized adjunction comparison. -/
@[reassoc]
theorem derivedIso_hom_comparison (n : ℕ) :
    (derivedIso a b r M F h ed K n).hom =
      ((SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (Comonad.resolutionAugmented a.toComonad M) h ed).isoLeftDerivedObj K n).hom ≫
        (coefficientHomologyIso a b r M F h ed K n).hom := by
  let P := SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
    (Comonad.resolutionAugmented a.toComonad M) h ed
  let Q := targetResolution a b r M F h ed
  have hn := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 M) P Q (normalizedIso a b r M).hom
      (normalizedIso_projective_π_zero a b r M F h ed) K n
  simpa only [Functor.map_id, Category.id_comp] using hn

/-- The complete derived computation iso is the source computation followed by actual transport. -/
theorem derivedIso_eq_comparison (n : ℕ) :
    (SimplicialObject.Augmented.normalizedProjectiveResolutionOfExtraDegeneracy F
        (Comonad.resolutionAugmented a.toComonad M) h ed).isoLeftDerivedObj K n ≪≫
      coefficientHomologyIso a b r M F h ed K n = derivedIso a b r M F h ed K n := by
  apply Iso.ext
  exact (derivedIso_hom_comparison a b r M F h ed K n).symm

variable {K} {K' : C ⥤ A} [K'.Additive]

/-- An actual coefficient transformation commutes with the native target derived computation. -/
@[reassoc]
theorem derivedIso_coefficient (τ : K ⟶ K') (n : ℕ) :
    (NatTrans.leftDerived τ n).app M ≫ (derivedIso a b r M F h ed K' n).hom =
      (derivedIso a b r M F h ed K n).hom ≫
        HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (targetResolution a b r M F h ed).complex) n := by
  let Q := targetResolution a b r M F h ed
  rw [ProjectiveResolution.leftDerived_app_eq τ Q n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse computation retains the same actual coefficient transformation. -/
@[reassoc]
theorem derivedIso_coefficient_inv (τ : K ⟶ K') (n : ℕ) :
    (derivedIso a b r M F h ed K n).inv ≫ (NatTrans.leftDerived τ n).app M =
      HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (targetResolution a b r M F h ed).complex) n ≫
        (derivedIso a b r M F h ed K' n).inv := by
  let Q := targetResolution a b r M F h ed
  rw [ProjectiveResolution.leftDerived_app_eq τ Q n]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end DerivedComputation

/-- Two actual right comparisons yield homotopic normalized maps with the same identity point. -/
def normalizedIsoChoiceHomotopy (r' : R₀ ≅ R₁) :
    _root_.Homotopy (normalizedIso a b r M).hom (normalizedIso a b r' M).hom :=
  Comonad.normalizedResolutionChangeMapHomotopy F (iso a b r).hom M h
    (fun n => targetRawProjective a b r M n (h n)) ed (targetExtraDegeneracy a b r M F ed)
      (iso a b r').hom

/-- Additive coefficient functors preserve the actual comparison-choice homotopy. -/
def mappedNormalizedIsoChoiceHomotopy
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive] (r' : R₀ ≅ R₁) :
    _root_.Homotopy
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedIso a b r M).hom)
      ((K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedIso a b r' M).hom) :=
  K.mapHomotopy (normalizedIsoChoiceHomotopy a b r M F h ed r')

/-- The actual coefficient homology comparison is independent of the chosen right iso. -/
theorem coefficientHomologyIso_choice_eq
    {A : Type uA} [Category.{vA} A] [Abelian A] (K : C ⥤ A) [K.Additive]
    (r' : R₀ ≅ R₁) (n : ℕ) :
    coefficientHomologyIso a b r M F h ed K n =
      coefficientHomologyIso a b r' M F h ed K n := by
  apply Iso.ext
  exact (mappedNormalizedIsoChoiceHomotopy a b r M F h ed K r').homologyMap_eq n

section CoefficientTransformation

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {K K' : C ⥤ A} [K.Additive] [K'.Additive]

/-- Actual coefficient transformations commute with the one-sided earned homology comparison. -/
@[reassoc]
theorem coefficientHomologyIso_coefficient (τ : K ⟶ K') (n : ℕ) :
    HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (NormalizedAugmentation.complex (Comonad.resolutionAugmented a.toComonad M))) n ≫
      (coefficientHomologyIso a b r M F h ed K' n).hom =
    (coefficientHomologyIso a b r M F h ed K n).hom ≫
      HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (targetResolution a b r M F h ed).complex) n :=
  Comonad.mappedNormalizedResolutionHomologyIso_coefficient τ (iso a b r) M n

/-- Literal coefficient complex augmentations retain the actual one-sided comparison. -/
@[reassoc]
theorem coefficientAugmentation_comparison (K : C ⥤ A) [K.Additive] :
    (K.mapHomologicalComplex (ComplexShape.down ℕ)).map (normalizedIso a b r M).hom ≫
        Comonad.coefficientNormalizedResolutionAugmentation K b.toComonad M =
      Comonad.coefficientNormalizedResolutionAugmentation K a.toComonad M :=
  Comonad.coefficientNormalizedResolutionAugmentation_change K (iso a b r).hom M

end CoefficientTransformation

end Normalization

section DerivedDiagrams

variable [Abelian C] [HasProjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ E) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  {J : Type uJ} [Category.{vJ} J] (U : J ⥤ C)
  (h : ∀ (j : J) (n : ℕ),
    Projective ((Comonad.resolutionAugmented a.toComonad (U.obj j)).left.obj (op ⦋n⦌)))
  (ed : ∀ j : J, SimplicialObject.Augmented.ExtraDegeneracy
    (NormalizedAugmentation.mapped F (Comonad.resolutionAugmented a.toComonad (U.obj j))))
  {A : Type uA} [Category.{vA} A] [Abelian A]

/-- One source resolution diagram computes the derived functor on the actual target bars. -/
def derivedTargetDiagramIso (K : C ⥤ A) [K.Additive] (n : ℕ) :
    U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad ⋙
        SimplicialObject.Augmented.point ⋙ K.leftDerived n ≅
      NormalizedResolutionDerivedDiagram.homologyDiagram
        (U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad) K n :=
  NormalizedResolutionDerivedDiagram.leftDerivedIso F
    (U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad)
    (fun j n => targetRawProjective a b r (U.obj j) n (h j n))
    (fun j => targetExtraDegeneracy a b r (U.obj j) F (ed j)) K n

/-- The actual diagram computation keeps the native target resolution computation component. -/
@[simp]
theorem derivedTargetDiagramIso_app (K : C ⥤ A) [K.Additive] (n : ℕ) (j : J) :
    (derivedTargetDiagramIso a b r F U h ed K n).app j =
      derivedIso a b r (U.obj j) F (h j) (ed j) K n := rfl

/-- Actual bar-diagram comparison coheres with the native source and target derived computations. -/
@[reassoc]
theorem derivedTargetDiagramIso_comparison (K : C ⥤ A) [K.Additive] (n : ℕ) :
    Functor.whiskerRight
        (Functor.whiskerRight (barDiagramIso a b r U).hom SimplicialObject.Augmented.point)
        (K.leftDerived n) ≫ (derivedTargetDiagramIso a b r F U h ed K n).hom =
      (NormalizedResolutionDerivedDiagram.leftDerivedIso F
        (U ⋙ Comonad.resolutionAugmentedFunctor a.toComonad) h ed K n).hom ≫
      Functor.whiskerRight
        (Functor.whiskerRight
          (Functor.whiskerRight (barDiagramIso a b r U).hom SimplicialObject.Augmented.drop)
          (normalizedMooreComplex C))
        (K.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
          HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n) :=
  NormalizedResolutionDerivedDiagram.leftDerivedIso_diagram_naturality F
    (U ⋙ Comonad.resolutionAugmentedFunctor a.toComonad) h ed (barDiagramIso a b r U).hom
      (fun j n => targetRawProjective a b r (U.obj j) n (h j n))
      (fun j => targetExtraDegeneracy a b r (U.obj j) F (ed j)) K n

/-- Coefficient transformations retain the actual target diagram computation. -/
@[reassoc]
theorem derivedTargetDiagramIso_coefficient
    {K K' : C ⥤ A} [K.Additive] [K'.Additive] (τ : K ⟶ K') (n : ℕ) :
    Functor.whiskerLeft
        (U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad ⋙ SimplicialObject.Augmented.point)
        (NatTrans.leftDerived τ n) ≫ (derivedTargetDiagramIso a b r F U h ed K' n).hom =
      (derivedTargetDiagramIso a b r F U h ed K n).hom ≫
        Functor.whiskerLeft
          (U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad ⋙
            SimplicialObject.Augmented.drop ⋙ normalizedMooreComplex C)
          (Functor.whiskerRight (τ.mapHomologicalComplex (ComplexShape.down ℕ))
            (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n)) :=
  NormalizedResolutionDerivedDiagram.leftDerivedIso_coefficient_naturality F
    (U ⋙ Comonad.resolutionAugmentedFunctor b.toComonad)
      (fun j n => targetRawProjective a b r (U.obj j) n (h j n))
      (fun j => targetExtraDegeneracy a b r (U.obj j) F (ed j)) τ n

end DerivedDiagrams

end CategoryTheory.Adjunction.ComonadChoice

end
