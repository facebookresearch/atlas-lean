/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.RegularMapDescent
import Mathlib.Topology.Category.TopCat.GrothendieckTopology

/-!
# Regular-map descent consumers

A purely topological, non-manifold fixture has two proper overlapping charts on a discrete
three-point space. It exercises actual inverse-on-range lifts, nonconstant matching sections,
choice-independent glued values, generated covering sieves, and refinement along a nonidentity
map. No normed-field, manifold, product, or site-pullback hypotheses enter the generic clients.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace RegularMapDescentTests

private def continuousStructure : LocalMapStructure (𝟭 TopCat) where
  IsRegular := Continuous
  map_regular f := f.hom.continuous
  ofRegular f hf := TopCat.ofHom ⟨f, hf⟩
  map_ofRegular _ _ _ := rfl
  OpenEmbeddings := TopCat.isOpenEmbedding
  open_embedding f hf := {
    isOpenEmbedding := hf
    inverse_comp_regular := fun g hRange ↦ by
      have hg : Continuous (fun x ↦ (⟨g x, hRange x⟩ : Set.range f)) := by fun_prop
      exact hf.toHomeomorph.symm.continuous.comp hg }
  Basis := TopCat.isOpenEmbedding
  basis_open _ hf := hf
  basis_neighborhood X s hs x hx := by
    let U := TopCat.of s
    let k : U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨U, k, hs.isOpenEmbedding_subtypeVal, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact z.2
  local_regular f hlocal := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U, k, hk, ⟨y, rfl⟩, hreg⟩ := hlocal x
    exact hk.continuousAt_iff.mp hreg.continuousAt

private inductive Three
  | left | middle | right
  deriving DecidableEq

private instance : TopologicalSpace Three := ⊥
private instance : DiscreteTopology Three := ⟨rfl⟩

private def whole : TopCat := TopCat.of Three
private def piece (i : Bool) : Set Three :=
  if i then {Three.left, Three.middle} else {Three.middle, Three.right}
private def chart (i : Bool) : TopCat := TopCat.of (piece i)
private def arrow (i : Bool) : chart i ⟶ whole :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
private def cover : Presieve whole := Presieve.ofArrows chart arrow

private lemma arrow_open (i : Bool) : TopCat.isOpenEmbedding (arrow i) :=
  (isOpen_discrete (piece i)).isOpenEmbedding_subtypeVal

private lemma cover_covering : continuousStructure.IsOpenCovering cover := by
  constructor
  · apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff
      ((𝟭 TopCat) ⋙ forget TopCat)).mpr
    intro x
    cases x with
    | left => exact ⟨true, ⟨Three.left, by simp [piece]⟩, rfl⟩
    | middle => exact ⟨true, ⟨Three.middle, by simp [piece]⟩, rfl⟩
    | right => exact ⟨false, ⟨Three.right, by simp [piece]⟩, rfl⟩
  · intro U f hf
    obtain ⟨i⟩ := hf
    exact arrow_open i

-- Both charts are proper, and the middle point lies in their genuine overlap.
example : Three.right ∉ Set.range (arrow true) := by
  rintro ⟨x, hx⟩
  have hmem := x.2
  change x.1 = Three.right at hx
  rw [hx] at hmem
  simp [piece] at hmem
example : Three.left ∉ Set.range (arrow false) := by
  rintro ⟨x, hx⟩
  have hmem := x.2
  change x.1 = Three.left at hx
  rw [hx] at hmem
  simp [piece] at hmem
example : Three.middle ∈ Set.range (arrow true) ∩ Set.range (arrow false) := by
  constructor
  · exact ⟨⟨Three.middle, by simp [piece]⟩, rfl⟩
  · exact ⟨⟨Three.middle, by simp [piece]⟩, rfl⟩

private def coloring : whole ⟶ whole := TopCat.ofHom
  ⟨fun x ↦ match x with
    | Three.left => Three.middle
    | Three.middle => Three.right
    | Three.right => Three.left, continuous_of_discreteTopology⟩
private def sections : cover.FamilyOfElements (yoneda.obj whole) := fun _ f _ ↦ f ≫ coloring
private lemma sections_compatible : sections.Compatible :=
  Presieve.is_compatible_of_exists_amalgamation sections ⟨coloring, fun _ _ _ ↦ rfl⟩
private def functionData := continuousStructure.yonedaFunctionData whole

example : continuousStructure.gluedFunction functionData cover_covering sections Three.left =
    Three.middle := by
  have h := continuousStructure.gluedFunction_cover functionData cover_covering sections
    sections_compatible (arrow true) (Presieve.ofArrows.mk true)
    ⟨Three.left, by simp [piece]⟩
  exact h

example : continuousStructure.gluedFunction functionData cover_covering sections Three.right =
    Three.left := by
  have h := continuousStructure.gluedFunction_cover functionData cover_covering sections
    sections_compatible (arrow false) (Presieve.ofArrows.mk false)
    ⟨Three.right, by simp [piece]⟩
  exact h

example : functionData.eval (chart true) (sections (arrow true) (Presieve.ofArrows.mk true))
      ⟨Three.middle, by simp [piece]⟩ =
    functionData.eval (chart false) (sections (arrow false) (Presieve.ofArrows.mk false))
      ⟨Three.middle, by simp [piece]⟩ :=
  continuousStructure.compatible_value_eq functionData cover_covering sections sections_compatible
    (arrow true) (arrow false) (Presieve.ofArrows.mk true) (Presieve.ofArrows.mk false)
    ⟨Three.middle, by simp [piece]⟩ ⟨Three.middle, by simp [piece]⟩ rfl

example : Continuous (continuousStructure.gluedFunction functionData cover_covering sections) :=
  continuousStructure.gluedFunction_regular functionData cover_covering sections sections_compatible

example : cover.IsSheafFor (yoneda.obj whole) :=
  continuousStructure.isSheafFor functionData cover_covering

private def amalgamation : whole ⟶ whole :=
  (continuousStructure.isSheafFor functionData cover_covering).amalgamate sections
    sections_compatible

example : amalgamation = coloring := by
  apply (continuousStructure.isSheafFor functionData cover_covering).isSeparatedFor.ext
  intro U f hf
  exact (continuousStructure.isSheafFor functionData cover_covering).valid_glue
    sections_compatible f hf

example : amalgamation Three.left = Three.middle := by
  have h := (continuousStructure.isSheafFor functionData cover_covering).valid_glue
    sections_compatible (arrow true) (Presieve.ofArrows.mk true)
  exact congrArg (fun f : chart true ⟶ whole ↦ f ⟨Three.left, by simp [piece]⟩) h

example : amalgamation Three.right = Three.left := by
  have h := (continuousStructure.isSheafFor functionData cover_covering).valid_glue
    sections_compatible (arrow false) (Presieve.ofArrows.mk false)
  exact congrArg (fun f : chart false ⟶ whole ↦ f ⟨Three.right, by simp [piece]⟩) h

example : (𝟭 TopCat).map
      (continuousStructure.chosenCoverPoint cover_covering Three.middle).2.1
      (continuousStructure.chosenCoverPoint cover_covering Three.middle).2.2.val = Three.middle :=
  (continuousStructure.chosenCoverPoint cover_covering Three.middle).2.2.property.2

private def folding : whole ⟶ whole := TopCat.ofHom
  ⟨fun x ↦ match x with
    | Three.left => Three.left
    | Three.middle => Three.middle
    | Three.right => Three.left, continuous_of_discreteTopology⟩
private lemma folding_range (x : Three) : folding x ∈ Set.range (arrow true) := by
  cases x with
  | left => exact ⟨⟨Three.left, by simp [piece]⟩, rfl⟩
  | middle => exact ⟨⟨Three.middle, by simp [piece]⟩, rfl⟩
  | right => exact ⟨⟨Three.left, by simp [piece]⟩, rfl⟩
private theorem embeddingData : RegularOpenEmbedding (𝟭 TopCat)
    continuousStructure.IsRegular (arrow true) :=
  continuousStructure.open_embedding (arrow true) (arrow_open true)
private abbrev lift := continuousStructure.factor (arrow true) embeddingData folding folding_range

example : (lift Three.middle).1 = Three.middle := by
  have h := congrArg (fun f : whole ⟶ whole ↦ f Three.middle)
    (continuousStructure.factor_fac (arrow true) embeddingData folding folding_range)
  exact h

example : (lift Three.right).1 = Three.left := by
  have h := congrArg (fun f : whole ⟶ whole ↦ f Three.right)
    (continuousStructure.factor_fac (arrow true) embeddingData folding folding_range)
  exact h

example (x : piece true) : embeddingData.isOpenEmbedding.toHomeomorph.symm
    ⟨arrow true x, ⟨x, rfl⟩⟩ = x :=
  embeddingData.isOpenEmbedding.toHomeomorph.symm_apply_apply x

example (y : Set.range (arrow true)) : arrow true
    (embeddingData.isOpenEmbedding.toHomeomorph.symm y) = y.1 :=
  congrArg Subtype.val (embeddingData.isOpenEmbedding.toHomeomorph.apply_symm_apply y)

example : lift ≫ arrow true = folding :=
  continuousStructure.factor_fac (arrow true) embeddingData folding folding_range

example (l : whole ⟶ chart true) (hl : l ≫ arrow true = folding) : l = lift :=
  continuousStructure.factor_unique (arrow true) embeddingData folding folding_range l hl

example : continuousStructure.pullbackRefinement cover folding (𝟙 whole) := by
  refine ⟨Topology.IsOpenEmbedding.id,
    chart true, lift, arrow true, Presieve.ofArrows.mk true, ?_⟩
  simpa using continuousStructure.factor_fac (arrow true) embeddingData folding folding_range

example : (continuousStructure.pullbackRefinement cover folding).FactorsThruAlong cover folding :=
  continuousStructure.pullbackRefinement_factorsThruAlong cover folding

example : continuousStructure.IsOpenCovering
    (continuousStructure.pullbackRefinement cover folding) :=
  continuousStructure.pullbackRefinement_covering cover_covering folding

example : continuousStructure.openCoverage.toPrecoverage =
    continuousStructure.openPrecoverage := rfl
example : Sieve.generate cover ∈ continuousStructure.openTopology whole :=
  continuousStructure.generate_mem_openTopology cover cover_covering
example : continuousStructure.openTopology.Subcanonical := inferInstance

-- Empty covers are allowed precisely at an empty space in this fixture.
example : continuousStructure.IsOpenCovering (⊥ : Presieve (TopCat.of PEmpty)) := by
  constructor
  · apply (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
      ((𝟭 TopCat) ⋙ forget TopCat)).mpr
    exact fun x ↦ PEmpty.elim x
  · intro U f hf
    exact hf.elim

example : ¬ continuousStructure.IsOpenCovering (⊥ : Presieve whole) := by
  intro h
  obtain ⟨U, f, hf, _⟩ := continuousStructure.cover_surjective h Three.left
  exact hf

-- Independent universes; faithfulness is needed only for the factorization and sheaf laws.
section Universes
universe u v t w a
variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{t})
  (D : LocalMapStructure F) (S : Cᵒᵖ ⥤ Type w) (A : Type a)
example (G : D.FunctionData S A) {X : C} {R : Presieve X} (hR : D.IsOpenCovering R)
    (s : R.FamilyOfElements S) : F.obj X → A :=
  D.gluedFunction G hR s
example {X : C} {R : Presieve X} (hR : D.IsOpenCovering R) (x : F.obj X) :
    Σ (U : C) (f : U ⟶ X), {u : F.obj U // R f ∧ F.map f u = x} :=
  D.chosenCoverPoint hR x
example {X Y Z : C} (f : X ⟶ Y) (d : RegularOpenEmbedding F D.IsRegular f) (g : Z ⟶ Y)
    (hRange : ∀ x, F.map g x ∈ Set.range (F.map f)) : Z ⟶ X :=
  D.factor f d g hRange
example {X Y : C} (R : Presieve X) (g : Y ⟶ X) :
    (D.pullbackRefinement R g).FactorsThruAlong R g :=
  D.pullbackRefinement_factorsThruAlong R g
variable [F.Faithful]
example (G : D.FunctionData S A) {X : C} {R : Presieve X} (hR : D.IsOpenCovering R) :
    R.IsSheafFor S :=
  D.isSheafFor G hR
example : D.openTopology.Subcanonical := inferInstance
end Universes

#print axioms CategoryTheory.LocalMapStructure.factor_fac
#print axioms CategoryTheory.LocalMapStructure.compatible_value_eq
#print axioms CategoryTheory.LocalMapStructure.gluedFunction_regular
#print axioms CategoryTheory.LocalMapStructure.isSheafFor
#print axioms CategoryTheory.LocalMapStructure.pullbackRefinement_covering
#print axioms CategoryTheory.LocalMapStructure.openTopology_subcanonical

end RegularMapDescentTests
