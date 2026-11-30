/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionHomotopyDiagram
public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Different conservative detectors on nonsplit polynomial bar diagrams

The residue F₃ at X = 0 is not projective over F₃[X], and evaluation has no module section.
Its raw adjunction bar terms are projective, by field-vector projectivity and native
adjunction transport. Restriction to field modules and its additive-group composite give
two different detector codomains. The second extra degeneracy is obtained by native
functor transport and the actual composition identification.

Two parallel-pair diagrams interchange the identity and scalar-two arrows. Their point
isomorphism has scalar-two and identity components. The independently projected normalized
unit class is formed before comparison. Native homology coordinates detect two at the first
component and one at the second, and prove that the first component is nonidentity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open AlgebraicTopology.NormalizedResolutionHomotopyDiagram
open scoped Simplicial

namespace NormalizedResolutionDetectorDiagramTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev E := AddCommGrpCat.{0}
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev L : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : L ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev B := adj.toComonad
private abbrev bar := Comonad.resolutionAugmentedFunctor B
private abbrev A := Comonad.resolutionAugmented B M
private abbrev V : D ⥤ E := forget₂ D E
private abbrev G : C ⥤ E := F ⋙ V

private instance : OfNat (F.obj M) 1 := ⟨show F.obj M from (1 : M)⟩
private instance : OfNat (((ChainComplex.single₀ C).obj A.right).X 0) 1 :=
  ⟨show ((ChainComplex.single₀ C).obj A.right).X 0 from (1 : M)⟩
private instance : OfNat (((ChainComplex.single₀ C).obj A.right).X 0) 2 :=
  ⟨show ((ChainComplex.single₀ C).obj A.right).X 0 from (2 : M)⟩

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }

private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  exact ⟨Polynomial.C a, Polynomial.eval_C⟩)

private theorem x_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]

private theorem residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [x_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have hs₀ : s.hom (1 : M) = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [hs₀, map_zero] at hv
  exact zero_ne_one hv

private theorem target_not_projective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)

private theorem restriction_exact (S : ShortComplex C) (hS : S.Exact) :
    (S.map F).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS

private instance : PreservesFiniteColimits F := by
  exact (((Functor.exact_tfae F).out 2 4).mp restriction_exact).2

private instance : F.PreservesHomology :=
  ((Functor.exact_tfae F).out 3 4).mpr ⟨inferInstance, inferInstance⟩

private instance : V.PreservesHomology :=
  ((Functor.exact_tfae V).out 3 4).mpr ⟨inferInstance, inferInstance⟩

private instance : V.ReflectsIsomorphisms :=
  CategoryTheory.reflectsIsomorphisms_forget₂ D E

private theorem raw_projective (n : ℕ) : Projective (A.left.obj (op ⦋n⦌)) := by
  let W := F.obj ((Comonad.comonadPow B n).obj M)
  have hW : Projective W := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k W)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj.map_projective W hW

private abbrev ed₀ := adj.resolutionExtraDegeneracy M

private def mappedCompositionIso (X : SimplicialObject.Augmented C) :
    ((whiskering D E).obj V).obj (NormalizedAugmentation.mapped F X) ≅
      NormalizedAugmentation.mapped G X := by
  refine Comma.isoMk (Functor.associator X.left F V) (Iso.refl _) ?_
  ext i
  simp [NormalizedAugmentation.mapped, SimplicialObject.Augmented.whiskering,
    SimplicialObject.Augmented.whiskeringObj, Functor.associator, Functor.constComp]

private def twice : M ⟶ M :=
  ModuleCat.ofHom ((2 : R) • (LinearMap.id : M →ₗ[R] M))

private theorem twice_unit : twice.hom (1 : M) = (2 : M) := by
  change evaluation (2 : R) * (1 : k) = 2
  rw [map_ofNat, mul_one]

private theorem twice_involution : twice ≫ twice = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change evaluation (2 : R) * (evaluation (2 : R) * a) = a
  have h : evaluation (2 : R) = (2 : k) := by simp only [map_ofNat]
  rw [h, ← mul_assoc]
  have h₂ : (2 : k) * 2 = 1 := by decide
  rw [h₂, one_mul]

private def twiceIso : M ≅ M where
  hom := twice
  inv := twice
  hom_inv_id := twice_involution
  inv_hom_id := twice_involution

private abbrev pointP := parallelPair (𝟙 M) twice
private abbrev pointQ := parallelPair twice (𝟙 M)
private abbrev P := pointP ⋙ bar
private abbrev Q := pointQ ⋙ bar

private def pointPairIso : pointP ≅ pointQ :=
  parallelPairIso (𝟙 M) twice twice (𝟙 M) twiceIso (Iso.refl M)
    (by simpa only [Category.id_comp] using twice_involution.symm)
    (by rfl)

private abbrev η : P ⟶ Q := Functor.whiskerRight pointPairIso.hom bar
private abbrev ξ : Q ⟶ P := Functor.whiskerRight pointPairIso.inv bar
private abbrev pointIso :
    P ⋙ SimplicialObject.Augmented.point ≅ Q ⋙ SimplicialObject.Augmented.point :=
  Functor.isoWhiskerRight pointPairIso (bar ⋙ SimplicialObject.Augmented.point)

private theorem pointIso_hom :
    pointIso.hom = Functor.whiskerRight η SimplicialObject.Augmented.point := rfl

private instance : IsIso (Functor.whiskerRight η SimplicialObject.Augmented.point) := by
  rw [← pointIso_hom]
  infer_instance

private def hP (j : WalkingParallelPair) (n : ℕ) :
    Projective ((P.obj j).left.obj (op ⦋n⦌)) := by
  cases j <;> exact raw_projective n

private def hQ (j : WalkingParallelPair) (n : ℕ) :
    Projective ((Q.obj j).left.obj (op ⦋n⦌)) := by
  cases j <;> exact raw_projective n

private def edFP (j : WalkingParallelPair) :
    ExtraDegeneracy (NormalizedAugmentation.mapped F (P.obj j)) := by
  cases j <;> exact ed₀

private def edFQ (j : WalkingParallelPair) :
    ExtraDegeneracy (NormalizedAugmentation.mapped F (Q.obj j)) := by
  cases j <;> exact ed₀

private def edGP (j : WalkingParallelPair) :
    ExtraDegeneracy (NormalizedAugmentation.mapped G (P.obj j)) :=
  ExtraDegeneracy.ofIso (mappedCompositionIso (P.obj j)) ((edFP j).map V)

private def edGQ (j : WalkingParallelPair) :
    ExtraDegeneracy (NormalizedAugmentation.mapped G (Q.obj j)) :=
  ExtraDegeneracy.ofIso (mappedCompositionIso (Q.obj j)) ((edFQ j).map V)

private abbrev comparisonFG :=
  comparisonIso F G P Q hP hQ edFP edGQ
    (asIso (Functor.whiskerRight η SimplicialObject.Augmented.point))
private abbrev comparisonGF :=
  comparisonIso G F P Q hP hQ edGP edFQ
    (asIso (Functor.whiskerRight η SimplicialObject.Augmented.point))

private abbrev res :=
  normalizedProjectiveResolutionOfExtraDegeneracy F A raw_projective ed₀
private abbrev K := res.complex
private abbrev quotient := HomotopyCategory.quotient C (ComplexShape.down ℕ)
private abbrev H₀ := HomotopyCategory.homologyFunctor C (ComplexShape.down ℕ) 0

private def rawUnit : A.left.obj (op ⦋0⦌) :=
  (adj.unit.app (F.obj M)).hom (1 : F.obj M)

private def unit : K.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex A.left).f 0).hom rawUnit

private theorem raw_unit : (A.hom.app (op ⦋0⦌)).hom rawUnit = (1 : M) := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (1 : F.obj M)
  change (A.hom.app (op ⦋0⦌)).hom rawUnit = (1 : M) at h
  exact h

private theorem included_unit :
    ((inclusionOfMooreComplexMap A.left).f 0).hom unit = rawUnit := by
  let T := (alternatingFaceMapComplex C).obj A.left
  have h := congrArg (fun f : T ⟶ T => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap A.left)
  have h' : (DoldKan.PInftyToNormalizedMooreComplex A.left).f 0 ≫
      (inclusionOfMooreComplexMap A.left).f 0 = 𝟙 (T.X 0) :=
    (HomologicalComplex.comp_f (DoldKan.PInftyToNormalizedMooreComplex A.left)
      (inclusionOfMooreComplexMap A.left) 0).symm.trans (h.trans DoldKan.PInfty_f_0)
  exact ConcreteCategory.congr_hom h' rawUnit

private theorem augmentation_unit : (res.π.f 0).hom unit = (1 : M) := by
  rw [normalizedProjectiveResolutionOfExtraDegeneracy_π, NormalizedAugmentation.augmentation,
    HomologicalComplex.comp_f]
  change (A.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap A.left).f 0).hom unit) = (1 : M)
  rw [included_unit]
  exact raw_unit

private abbrev barTwice := Comonad.resolutionHom B twice
private def normalizedTwice : K ⟶ K := (normalizedMooreComplex C).map barTwice.left

private theorem normalized_square :
    normalizedTwice ≫ res.π = res.π ≫ (ChainComplex.single₀ C).map twice :=
  NormalizedAugmentation.augmentation_naturality barTwice

private abbrev unitCycle := (ChainComplex.cycles₀Iso K).inv.hom unit
private abbrev unitClass := (K.homologyπ 0).hom unitCycle
private abbrev π₀ : K.X 0 ⟶ M := res.π.f 0
private abbrev decode : K.homology 0 ⟶ M :=
  HomologicalComplex.homologyMap res.π 0 ≫
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 A.right).hom

private theorem cycle_unit : (K.iCycles 0).hom unitCycle = unit := by
  have h : (ChainComplex.cycles₀Iso K).inv ≫ K.iCycles 0 = 𝟙 (K.X 0) :=
    (ChainComplex.cycles₀Iso K).inv_hom_id
  exact ConcreteCategory.congr_hom h unit

private theorem decode_projection : K.homologyπ 0 ≫ decode = K.iCycles 0 ≫ π₀ := by
  dsimp only [decode]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc, ChainComplex.single₀ObjXSelf,
    Category.comp_id]

private theorem decode_unitClass : decode.hom unitClass = (1 : M) := by
  have h := ConcreteCategory.congr_hom decode_projection unitCycle
  change decode.hom unitClass = π₀.hom ((K.iCycles 0).hom unitCycle) at h
  rw [cycle_unit, augmentation_unit] at h
  exact h

private theorem decode_map_square (f : K ⟶ K)
    (hf : f ≫ res.π = res.π ≫ (ChainComplex.single₀ C).map twice) :
    HomologicalComplex.homologyMap f 0 ≫ decode = decode ≫ twice := by
  dsimp only [decode]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hf,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality, ← Category.assoc]

private theorem decode_map_value (f : K ⟶ K)
    (hf : f ≫ res.π = res.π ≫ (ChainComplex.single₀ C).map twice) :
    decode.hom ((HomologicalComplex.homologyMap f 0).hom unitClass) = (2 : M) := by
  have h := ConcreteCategory.congr_hom (decode_map_square f hf) unitClass
  change decode.hom ((HomologicalComplex.homologyMap f 0).hom unitClass) =
    twice.hom (decode.hom unitClass) at h
  rw [decode_unitClass, twice_unit] at h
  exact h

private abbrev homologyCoordinate :
    H₀.obj (quotient.obj K) ≅ K.homology 0 :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.down ℕ) 0).app K

private def classAction (f : quotient.obj K ⟶ quotient.obj K) : K.homology 0 ⟶ K.homology 0 :=
  homologyCoordinate.inv ≫ (H₀.map f ≫ homologyCoordinate.hom)

private theorem classAction_quotient (f : K ⟶ K) :
    classAction (quotient.map f) = HomologicalComplex.homologyMap f 0 := by
  have h := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.down ℕ) 0).hom.naturality f
  change H₀.map (quotient.map f) ≫ homologyCoordinate.hom =
    homologyCoordinate.hom ≫ HomologicalComplex.homologyMap f 0 at h
  change homologyCoordinate.inv ≫ (H₀.map (quotient.map f) ≫ homologyCoordinate.hom) =
    HomologicalComplex.homologyMap f 0
  rw [h, Iso.inv_hom_id_assoc]

private theorem classAction_id :
    classAction (𝟙 (quotient.obj K)) = 𝟙 (K.homology 0) := by
  change homologyCoordinate.inv ≫ (H₀.map (𝟙 (quotient.obj K)) ≫ homologyCoordinate.hom) = 𝟙 _
  rw [H₀.map_id, Category.id_comp, homologyCoordinate.inv_hom_id]

private theorem comparisonFG_actual :
    comparisonFG.hom = homotopyDiagramMap η :=
  comparisonIso_hom_eq_actual F G P Q hP hQ edFP edGQ η

private theorem comparisonFG_zero :
    comparisonFG.hom.app WalkingParallelPair.zero = quotient.map normalizedTwice := by
  have h := congrArg (fun f : homotopyDiagram P ⟶ homotopyDiagram Q =>
    f.app WalkingParallelPair.zero) comparisonFG_actual
  simpa only [homotopyDiagramMap_app] using h

private theorem comparisonFG_one :
    comparisonFG.hom.app WalkingParallelPair.one = 𝟙 (quotient.obj K) := by
  have h := congrArg (fun f : homotopyDiagram P ⟶ homotopyDiagram Q =>
    f.app WalkingParallelPair.one) comparisonFG_actual
  have hη : η.app WalkingParallelPair.one = 𝟙 A := by
    change bar.map (𝟙 M) = 𝟙 A
    exact bar.map_id M
  have hleft : (η.app WalkingParallelPair.one).left = 𝟙 A.left :=
    congrArg (fun f : A ⟶ A => f.left) hη
  simpa only [homotopyDiagramMap_app, hleft,
    (normalizedMooreComplex C).map_id, quotient.map_id] using h

private theorem comparisons_detector_independent : comparisonFG.hom = comparisonGF.hom :=
  comparisonMap_detector_independent F G P Q hP hQ edFP edGQ edGP edFQ
    (Functor.whiskerRight η SimplicialObject.Augmented.point)

private theorem comparison_zero_value :
    decode.hom ((classAction (comparisonFG.hom.app WalkingParallelPair.zero)).hom unitClass) =
      (2 : M) := by
  rw [comparisonFG_zero, classAction_quotient]
  exact decode_map_value normalizedTwice normalized_square

private theorem comparison_one_value :
    decode.hom ((classAction (comparisonFG.hom.app WalkingParallelPair.one)).hom unitClass) =
      (1 : M) := by
  rw [comparisonFG_one, classAction_id]
  exact decode_unitClass

private theorem comparison_zero_nonidentity :
    comparisonFG.hom.app WalkingParallelPair.zero ≠ 𝟙 (quotient.obj K) := by
  intro h
  have hv := comparison_zero_value
  rw [h, classAction_id] at hv
  change decode.hom unitClass = (2 : M) at hv
  rw [decode_unitClass] at hv
  exact (by decide : (1 : k) ≠ 2) hv

private theorem P_map_left :
    (homotopyDiagram P).map WalkingParallelPairHom.left = 𝟙 (quotient.obj K) := by
  have h : (Comonad.resolutionHom B (𝟙 M)).left = 𝟙 A.left :=
    congrArg (fun f : A ⟶ A => f.left) (Comonad.resolutionHom_id B M)
  change quotient.map ((normalizedMooreComplex C).map
    (Comonad.resolutionHom B (𝟙 M)).left) = 𝟙 _
  rw [h, (normalizedMooreComplex C).map_id, quotient.map_id]

private theorem Q_map_left :
    (homotopyDiagram Q).map WalkingParallelPairHom.left = quotient.map normalizedTwice :=
  rfl

private theorem no_identity_component_comparison :
    ¬ ∃ α : homotopyDiagram P ⟶ homotopyDiagram Q,
      α.app WalkingParallelPair.zero = 𝟙 (quotient.obj K) ∧
        α.app WalkingParallelPair.one = 𝟙 (quotient.obj K) := by
  rintro ⟨α, h₀, h₁⟩
  have h := α.naturality WalkingParallelPairHom.left
  rw [P_map_left, Q_map_left, h₀, h₁, Category.id_comp, Category.comp_id] at h
  apply comparison_zero_nonidentity
  rw [comparisonFG_zero]
  exact h.symm

example : ¬ Projective M := target_not_projective

example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit

example : (Polynomial.X : R) • (1 : M) = 0 ∧ (Polynomial.X : R) ≠ 0 :=
  ⟨x_torsion, Polynomial.X_ne_zero⟩

example : ∀ j : WalkingParallelPair, ∀ n : ℕ,
    Projective ((P.obj j).left.obj (op ⦋n⦌)) := hP

example : ∀ j : WalkingParallelPair,
    ExtraDegeneracy (NormalizedAugmentation.mapped G (Q.obj j)) := edGQ

example : decode.hom unitClass = (1 : M) ∧ unitClass ≠ 0 := by
  refine ⟨decode_unitClass, ?_⟩
  intro h
  have hv := decode_unitClass
  rw [h, map_zero] at hv
  exact zero_ne_one hv

example :
    decode.hom ((HomologicalComplex.homologyMap normalizedTwice 0).hom unitClass) = (2 : M) :=
  decode_map_value normalizedTwice normalized_square

example : comparisonFG.hom = homotopyDiagramMap η := comparisonFG_actual

example : comparisonFG.hom = comparisonGF.hom := comparisons_detector_independent

example :
    decode.hom ((classAction (comparisonFG.hom.app WalkingParallelPair.zero)).hom unitClass) =
      (2 : M) := comparison_zero_value

example :
    decode.hom ((classAction (comparisonGF.hom.app WalkingParallelPair.zero)).hom unitClass) =
      (2 : M) := by
  rw [← comparisons_detector_independent]
  exact comparison_zero_value

example :
    decode.hom ((classAction (comparisonFG.hom.app WalkingParallelPair.one)).hom unitClass) =
      (1 : M) := comparison_one_value

example : comparisonFG.hom.app WalkingParallelPair.zero ≠ 𝟙 (quotient.obj K) :=
  comparison_zero_nonidentity

example :
    ¬ ∃ α : homotopyDiagram P ⟶ homotopyDiagram Q,
      α.app WalkingParallelPair.zero = 𝟙 (quotient.obj K) ∧
        α.app WalkingParallelPair.one = 𝟙 (quotient.obj K) :=
  no_identity_component_comparison

example : chosenIso F P hP edFP = chosenIso G P hP edGP :=
  chosenIso_detector_independent F G P hP edFP edGP

example :
    Functor.whiskerRight (Functor.whiskerRight η SimplicialObject.Augmented.point)
        (projectiveResolutions C) ≫ (chosenIso G Q hQ edGQ).hom =
      (chosenIso F P hP edFP).hom ≫ homotopyDiagramMap η :=
  chosenIso_diagram_naturality F G P Q hP hQ edFP edGQ η

example :
    comparisonMap F G P Q hP hQ edFP edGQ
        (Functor.whiskerRight η SimplicialObject.Augmented.point) =
      (chosenIso F P hP edFP).inv ≫
        Functor.whiskerRight (Functor.whiskerRight η SimplicialObject.Augmented.point)
          (projectiveResolutions C) ≫ (chosenIso G Q hQ edGQ).hom :=
  comparisonMap_eq_chosen F G P Q hP hQ edFP edGQ
    (Functor.whiskerRight η SimplicialObject.Augmented.point)

end NormalizedResolutionDetectorDiagramTests

end
