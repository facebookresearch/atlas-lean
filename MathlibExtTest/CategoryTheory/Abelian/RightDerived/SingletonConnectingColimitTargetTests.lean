/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ConnectingColimitComposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitPostcompositionMatrix
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Limits
public meta import Mathlib.Tactic

/-!
# A noninvertible exact-target map on a singleton connecting colimit

The native kernel sequence of the identity of the integer module is an actual
short exact input. Its singleton diagram has an original zeroth-derived source
class obtained from the original unit and colimit injection, before decoding.
The computed reader takes it to one. The exact-target transformation multiplying
by two takes the same class to a class with readout two, and its Arrow map is
not invertible. The source diagram is a genuine singleton diagram, while the
target transformation is nonzero and noninvertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.SingletonConnectingColimitTarget

abbrev C := ModuleCat.{0} ℤ
abbrev J := Discrete Unit
abbrev F : C ⥤ C := 𝟭 C
abbrev M : C := ModuleCat.of ℤ ℤ

/-- The native kernel sequence of the identity, with its earned short exactness. -/
def inputSequence : ShortComplex.ShortExactSequences C :=
  ⟨ShortComplex.kernelSequence (𝟙 M), by exact ShortComplex.kernelSequence_shortExact _⟩

/-- The original short exact input as a singleton diagram. -/
def S : J ⥤ ShortComplex.ShortExactSequences C := (Functor.const J).obj inputSequence

abbrev sourceDiagram : J ⥤ C :=
  S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃ ⋙ F.rightDerived 0

/-- The literal singleton cocone has identity source maps. -/
def sourceSingletonCocone : Cocone sourceDiagram where
  pt := (F.rightDerived 0).obj M
  ι :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ _ => by simp [sourceDiagram, S] }

/-- The singleton cocone is colimit by its original one-component universal property. -/
def sourceSingletonIsColimit : IsColimit sourceSingletonCocone where
  desc c := c.ι.app (Discrete.mk ())
  fac c j := by
    rcases j with ⟨⟨⟩⟩
    simp [sourceSingletonCocone]
  uniq c m hm := by simpa [sourceSingletonCocone] using hm (Discrete.mk ())

/-- The computed singleton colimit chart, before the native zeroth-derived reader. -/
def sourceSingletonIso : colimit sourceDiagram ≅ (F.rightDerived 0).obj M :=
  (colimit.isColimit sourceDiagram).coconePointUniqueUpToIso sourceSingletonIsColimit

/-- The reader uses the original native zeroth-derived comparison. -/
def readerIso : (F.rightDerivedConnectingColimitArrow 0 S).left ≅ M :=
  sourceSingletonIso ≪≫ F.rightDerivedZeroIsoSelf.app M

/-- The original source class is a unit value followed by the native colimit injection. -/
def originalClass : (F.rightDerivedConnectingColimitArrow 0 S).left :=
  colimit.ι sourceDiagram (Discrete.mk ()) (F.toRightDerivedZero.app M (1 : ℤ))

theorem readerIso_injection :
    colimit.ι sourceDiagram (Discrete.mk ()) ≫ readerIso.hom =
      (F.rightDerivedZeroIsoSelf.app M).hom := by
  change colimit.ι sourceDiagram (Discrete.mk ()) ≫
    (sourceSingletonIso.hom ≫ (F.rightDerivedZeroIsoSelf.app M).hom) = _
  rw [← Category.assoc]
  have h : colimit.ι sourceDiagram (Discrete.mk ()) ≫ sourceSingletonIso.hom = 𝟙 _ :=
    (colimit.isColimit sourceDiagram).comp_coconePointUniqueUpToIso_hom
      sourceSingletonIsColimit (Discrete.mk ())
  rw [h, Category.id_comp]

theorem reader_originalClass : readerIso.hom originalClass = (1 : ℤ) := by
  change ((F.toRightDerivedZero.app M ≫ colimit.ι sourceDiagram (Discrete.mk ())) ≫
    readerIso.hom) (1 : ℤ) = 1
  rw [Category.assoc, readerIso_injection]
  exact congrArg (fun f => f (1 : ℤ)) (F.rightDerivedZeroIsoSelf_inv_hom_id_app M)

theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  have e := reader_originalClass
  rw [h] at e
  norm_num at e

/-- A nonzero target transformation between actual exact identity targets. -/
def β : (𝟭 C : C ⥤ C) ⟶ 𝟭 C := (2 : ℕ) • 𝟙 (𝟭 C)

def targetMap :=
  F.rightDerivedConnectingColimitTargetMap (𝟭 C) (𝟭 C) β 0 S

theorem targetMap_left : targetMap.left = β.app (F.rightDerivedConnectingColimitArrow 0 S).left
    := by
  exact congrArg (fun f => f.left) (F.rightDerivedConnectingColimitTargetMap_id_targets β 0 S)

theorem targetMap_originalClass_read : readerIso.hom (targetMap.left originalClass) = (2 : ℤ) := by
  rw [targetMap_left]
  calc
    _ = β.app M (readerIso.hom originalClass) :=
      congrArg (fun f => f originalClass) (β.naturality readerIso.hom).symm
    _ = 2 := by simpa only [reader_originalClass] using (by norm_num [β] : β.app M (1 : ℤ) = 2)

theorem targetMap_not_isIso : ¬ IsIso targetMap := by
  intro h
  letI : IsIso targetMap := h
  have ha : IsIso (β.app (F.rightDerivedConnectingColimitArrow 0 S).left) := by
    rw [← targetMap_left]
    infer_instance
  let e : Arrow.mk (β.app (F.rightDerivedConnectingColimitArrow 0 S).left) ≅ Arrow.mk (β.app M) :=
    Arrow.isoMk readerIso readerIso (β.naturality readerIso.hom)
  have hm : IsIso (β.app M) := (Arrow.isIso_iff_isIso_of_isIso e.hom).mp ha
  rw [ConcreteCategory.isIso_iff_bijective] at hm
  obtain ⟨x, hx⟩ := hm.2 (1 : ℤ)
  change (2 : ℕ) • x = 1 at hx
  simp only [nsmul_eq_mul] at hx
  omega

example : readerIso.hom originalClass ≠ 0 := by rw [reader_originalClass]; decide
example : readerIso.hom (targetMap.left originalClass) ≠ 1 := by
  rw [targetMap_originalClass_read]
  decide

/-! The canonical ordinary-derived colimit comparison uses the same original
singleton class and target map; positive degrees below are earned zero cases. -/

/-- The original input module diagram, before right derivation. -/
def inputDiagram : J ⥤ C := S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃

/-- The underived singleton cocone is the original identity cocone on integers. -/
def inputSingletonCocone : Cocone inputDiagram where
  pt := M
  ι := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => by simp [inputDiagram, S] }

def inputSingletonIsColimit : IsColimit inputSingletonCocone where
  desc c := c.ι.app (Discrete.mk ())
  fac c j := by rcases j with ⟨⟨⟩⟩; simp [inputSingletonCocone]
  uniq c m hm := by simpa [inputSingletonCocone] using hm (Discrete.mk ())

/-- The original underived colimit chart is proved from the singleton cocone. -/
def inputSingletonIso : colimit inputDiagram ≅ M :=
  (colimit.isColimit inputDiagram).coconePointUniqueUpToIso inputSingletonIsColimit

theorem inputSingletonIso_injection :
    colimit.ι inputDiagram (Discrete.mk ()) ≫ inputSingletonIso.hom = 𝟙 M :=
  (colimit.isColimit inputDiagram).comp_coconePointUniqueUpToIso_hom
    inputSingletonIsColimit (Discrete.mk ())

/-- The actual comparison target reader uses only the native mapped input Iso and R0 reader. -/
def comparisonTargetReader : (F.rightDerived 0).obj (colimit inputDiagram) ≅ M :=
  (F.rightDerived 0).mapIso inputSingletonIso ≪≫ F.rightDerivedZeroIsoSelf.app M

/-- The canonical comparison agrees with the original source reader on every injection. -/
theorem comparison_original_reader :
    (F.rightDerivedColimitComparison 0).app inputDiagram ≫ comparisonTargetReader.hom =
      readerIso.hom := by
  apply colimit.hom_ext
  intro j
  rcases j with ⟨⟨⟩⟩
  calc
    _ = (F.rightDerived 0).map (colimit.ι inputDiagram (Discrete.mk ())) ≫
        comparisonTargetReader.hom := by
      rw [← Category.assoc, F.rightDerivedColimitComparison_ι]
    _ = (F.rightDerivedZeroIsoSelf.app M).hom := by
      change (F.rightDerived 0).map (colimit.ι inputDiagram (Discrete.mk ())) ≫
        ((F.rightDerived 0).map inputSingletonIso.hom ≫
          (F.rightDerivedZeroIsoSelf.app M).hom) = _
      rw [← Category.assoc, ← (F.rightDerived 0).map_comp,
        inputSingletonIso_injection, (F.rightDerived 0).map_id, Category.id_comp]
    _ = _ := readerIso_injection.symm

/-- The same original raw class is sent through the actual canonical comparison. -/
def comparisonClass : (F.rightDerived 0).obj (colimit inputDiagram) :=
  (F.rightDerivedColimitComparison 0).app inputDiagram originalClass

theorem comparisonClass_read : comparisonTargetReader.hom comparisonClass = (1 : ℤ) := by
  change ((F.rightDerivedColimitComparison 0).app inputDiagram ≫
    comparisonTargetReader.hom) originalClass = 1
  rw [comparison_original_reader]
  exact reader_originalClass

/-- The original source target-beta map is the actual coefficient colimit map. -/
def comparisonSourceMap : colimit sourceDiagram ⟶ colimit sourceDiagram :=
  colim.map (whiskerLeft inputDiagram (NatTrans.rightDerived β 0))

theorem comparisonSourceMap_original : comparisonSourceMap = targetMap.left :=
  (F.rightDerivedConnectingColimitTargetMap_endpoints (𝟭 C) (𝟭 C) β 0 S).1.symm

/-- The original coefficient map acts at the target of the canonical comparison. -/
def comparisonTargetMap := (NatTrans.rightDerived β 0).app (colimit inputDiagram)

theorem comparison_coefficient_square :
    comparisonSourceMap ≫ (F.rightDerivedColimitComparison 0).app inputDiagram =
      (F.rightDerivedColimitComparison 0).app inputDiagram ≫ comparisonTargetMap :=
  NatTrans.congr_app (F.rightDerivedColimitComparison_coefficient_naturality F β 0) inputDiagram

theorem comparisonTargetMap_class_read :
    comparisonTargetReader.hom (comparisonTargetMap comparisonClass) = (2 : ℤ) := by
  have h := congrArg (fun f => f originalClass) comparison_coefficient_square
  change comparisonTargetReader.hom
    (comparisonTargetMap ((F.rightDerivedColimitComparison 0).app inputDiagram originalClass)) = 2
  rw [← h]
  change ((F.rightDerivedColimitComparison 0).app inputDiagram ≫
    comparisonTargetReader.hom) (comparisonSourceMap originalClass) = 2
  rw [comparison_original_reader, comparisonSourceMap_original]
  exact targetMap_originalClass_read

/-- Every positive target degree is actually zero by native exact-F vanishing. -/
theorem positive_target_isZero (n : ℕ) (hn : 0 < n) (X : J ⥤ C) :
    IsZero ((F.rightDerived n).obj (colimit X)) :=
  F.rightDerived_vanishesAbove_zero_of_exact n hn (colimit X)

/-- The positive colimit source is zero through the earned canonical comparison Iso. -/
theorem positive_source_isZero (n : ℕ) (hn : 0 < n) (X : J ⥤ C) :
    IsZero (colimit (X ⋙ F.rightDerived n)) := by
  letI : IsIso ((F.rightDerivedColimitComparison n).app X) :=
    F.rightDerivedColimitComparison_isIso n X
  exact (asIso ((F.rightDerivedColimitComparison n).app X)).isZero_iff.mpr
    (positive_target_isZero n hn X)

theorem positive_comparison_zero (n : ℕ) (hn : 0 < n) (X : J ⥤ C) :
    (F.rightDerivedColimitComparison n).app X = 0 :=
  (positive_target_isZero n hn X).eq_zero_of_tgt _

/-- The comparison remains an actual Iso, while the same source coefficient map is not. -/
theorem comparisonSourceMap_not_isIso : ¬ IsIso comparisonSourceMap := by
  intro h
  letI : IsIso targetMap.left := by rw [← comparisonSourceMap_original]; exact h
  have hz : IsZero (F.rightDerivedConnectingColimitArrow 0 S).right :=
    positive_source_isZero 1 (by decide)
      (S ⋙ (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁)
  letI : IsIso targetMap.right := hz.isIso hz targetMap.right
  exact targetMap_not_isIso (Arrow.isIso_of_isIso_left_of_isIso_right targetMap)

example : comparisonTargetReader.hom comparisonClass ≠ 0 := by rw [comparisonClass_read]; decide
example : comparisonTargetReader.hom (comparisonTargetMap comparisonClass) ≠ 1 := by
  rw [comparisonTargetMap_class_read]
  decide
example : IsZero ((F.rightDerived 1).obj (colimit inputDiagram)) :=
  positive_target_isZero 1 (by decide) inputDiagram
example : (F.rightDerivedColimitComparison 1).app inputDiagram = 0 :=
  positive_comparison_zero 1 (by decide) inputDiagram

/-! The exact-target matrix retains the original singleton class and
both coefficient maps. Its horizontal Iso is earned from exactness; the
coefficient transformation is still the original noninvertible doubling. -/

/-- The actual source vertical comparison for the exact identity target. -/
def matrixSourceIso : colimit sourceDiagram ≅ colimit sourceDiagram :=
  (F.rightDerivedColimitPostcompositionIso (𝟭 C) 0).app inputDiagram

/-- The actual ordinary-derived target vertical comparison at the input colimit. -/
def matrixTargetIso : (F.rightDerived 0).obj (colimit inputDiagram) ≅
    (F.rightDerived 0).obj (colimit inputDiagram) :=
  (F.rightDerivedCompIso (𝟭 C) 0).app (colimit inputDiagram)

/-- The identity target has the same original endpoint comparison, whose
identity law was proved on the canonical connecting colimit. -/
theorem matrixSourceIso_hom : matrixSourceIso.hom = 𝟙 _ := by
  change (F.rightDerivedConnectingColimitEndpointIso (𝟭 C)
    ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) 0 S).hom = 𝟙 _
  exact F.rightDerivedConnectingColimitEndpointIso_id
    ((ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃) 0 S

/-- Exactness and native singleton-colimit preservation earn the horizontal Iso. -/
theorem matrixHorizontal_isIso :
    IsIso ((F.rightDerivedColimitComparison 0).app inputDiagram) :=
  F.rightDerivedColimitComparison_isIso 0 inputDiagram

/-- The general matrix theorem specializes to these same two vertical maps. -/
theorem matrix_square :
    (F.rightDerivedColimitComparison 0).app inputDiagram ≫ matrixTargetIso.hom =
      matrixSourceIso.hom ≫ (F.rightDerivedColimitComparison 0).app inputDiagram :=
  NatTrans.congr_app (F.rightDerivedColimitComparison_postcomposition (𝟭 C) 0) inputDiagram

/-- Cancelling the earned horizontal Iso identifies the actual right vertical map. -/
theorem matrixTargetIso_hom : matrixTargetIso.hom = 𝟙 _ := by
  letI : IsIso ((F.rightDerivedColimitComparison 0).app inputDiagram) :=
    matrixHorizontal_isIso
  apply (cancel_epi ((F.rightDerivedColimitComparison 0).app inputDiagram)).mp
  simpa only [matrixSourceIso_hom, Category.id_comp, Category.comp_id] using matrix_square

/-- The source coefficient action is the original transformation on the source colimit. -/
def matrixSourceBeta : colimit sourceDiagram ⟶ colimit sourceDiagram :=
  β.app (colimit sourceDiagram)

/-- The right coefficient action is that same transformation on the derived input colimit. -/
def matrixTargetBeta : (F.rightDerived 0).obj (colimit inputDiagram) ⟶
    (F.rightDerived 0).obj (colimit inputDiagram) :=
  β.app ((F.rightDerived 0).obj (colimit inputDiagram))

/-- Arbitrary-target naturality identifies the original source coefficient map,
without assuming that the coefficient transformation is invertible. -/
theorem matrix_source_naturality :
    comparisonSourceMap ≫ matrixSourceIso.hom = matrixSourceIso.hom ≫ matrixSourceBeta :=
  NatTrans.congr_app
    (F.rightDerivedColimitPostcompositionIso_target_naturality (𝟭 C) (𝟭 C) β 0)
    inputDiagram

/-- The mapped derived coefficient map is exactly the original doubling on this colimit. -/
theorem matrix_source_coefficient_eq_beta : comparisonSourceMap = matrixSourceBeta := by
  simpa only [matrixSourceIso_hom, Category.comp_id, Category.id_comp]
    using matrix_source_naturality

/-- The original ordinary-derived target comparison retains the same beta square. -/
theorem matrix_target_naturality :
    comparisonTargetMap ≫ matrixTargetIso.hom = matrixTargetIso.hom ≫ matrixTargetBeta :=
  F.rightDerivedCompIso_hom_naturality_target_app (𝟭 C) (𝟭 C) β 0 (colimit inputDiagram)

/-- The target coefficient map is identified by the proved right vertical identity law. -/
theorem matrix_target_coefficient_eq_beta : comparisonTargetMap = matrixTargetBeta := by
  simpa only [matrixTargetIso_hom, Category.comp_id, Category.id_comp]
    using matrix_target_naturality

/-- The actual horizontal comparison intertwines the original two doubling maps. -/
theorem matrix_beta_square :
    matrixSourceBeta ≫ (F.rightDerivedColimitComparison 0).app inputDiagram =
      (F.rightDerivedColimitComparison 0).app inputDiagram ≫ matrixTargetBeta := by
  rw [← matrix_source_coefficient_eq_beta, ← matrix_target_coefficient_eq_beta]
  exact comparison_coefficient_square

/-- The original raw class is retained by the actual source vertical map. -/
theorem matrix_source_class : matrixSourceIso.hom originalClass = originalClass := by
  rw [matrixSourceIso_hom]

/-- The actual matrix source reader sees the same original unit value one. -/
theorem matrix_source_class_read : readerIso.hom (matrixSourceIso.hom originalClass) = 1 := by
  rw [matrix_source_class, reader_originalClass]

/-- The right vertical map retains the canonical comparison class, before reading it. -/
theorem matrix_target_class : matrixTargetIso.hom comparisonClass = comparisonClass := by
  rw [matrixTargetIso_hom]

/-- The actual matrix target reader also sees the original value one. -/
theorem matrix_target_class_read :
    comparisonTargetReader.hom (matrixTargetIso.hom comparisonClass) = 1 := by
  rw [matrix_target_class, comparisonClass_read]

/-- The source beta action sends the very same raw class to readout two. -/
theorem matrix_source_beta_read : readerIso.hom (matrixSourceBeta originalClass) = 2 := by
  rw [← matrix_source_coefficient_eq_beta, comparisonSourceMap_original]
  exact targetMap_originalClass_read

/-- The target beta action sends the comparison of that raw class to readout two. -/
theorem matrix_target_beta_read :
    comparisonTargetReader.hom (matrixTargetBeta comparisonClass) = 2 := by
  rw [← matrix_target_coefficient_eq_beta]
  exact comparisonTargetMap_class_read

/-- The same matrix square holds on the original class, before either reader is applied. -/
theorem matrix_beta_class :
    (F.rightDerivedColimitComparison 0).app inputDiagram (matrixSourceBeta originalClass) =
      matrixTargetBeta comparisonClass :=
  congrArg (fun f => f originalClass) matrix_beta_square

/-- The source doubling is noninvertible even though the horizontal comparison is an Iso. -/
theorem matrix_source_beta_not_isIso : ¬ IsIso matrixSourceBeta := by
  rw [← matrix_source_coefficient_eq_beta]
  exact comparisonSourceMap_not_isIso

/-- The actual horizontal Iso transports the same failure to the target doubling. -/
theorem matrix_target_beta_not_isIso : ¬ IsIso matrixTargetBeta := by
  intro h
  letI : IsIso ((F.rightDerivedColimitComparison 0).app inputDiagram) := matrixHorizontal_isIso
  let e : Arrow.mk matrixSourceBeta ≅ Arrow.mk matrixTargetBeta :=
    Arrow.isoMk (asIso ((F.rightDerivedColimitComparison 0).app inputDiagram))
      (asIso ((F.rightDerivedColimitComparison 0).app inputDiagram)) matrix_beta_square.symm
  exact matrix_source_beta_not_isIso ((Arrow.isIso_iff_isIso_of_isIso e.hom).mpr h)

example : readerIso.hom (matrixSourceIso.hom originalClass) ≠ 0 := by
  rw [matrix_source_class_read]
  decide

example : comparisonTargetReader.hom (matrixTargetIso.hom comparisonClass) ≠ 0 := by
  rw [matrix_target_class_read]
  decide

example : readerIso.hom (matrixSourceBeta originalClass) ≠ 1 := by
  rw [matrix_source_beta_read]
  decide

example : comparisonTargetReader.hom (matrixTargetBeta comparisonClass) ≠ 1 := by
  rw [matrix_target_beta_read]
  decide

example : IsIso ((F.rightDerivedColimitComparison 0).app inputDiagram) ∧
    ¬ IsIso matrixTargetBeta :=
  ⟨matrixHorizontal_isIso, matrix_target_beta_not_isIso⟩

end MathlibExtTest.SingletonConnectingColimitTarget
