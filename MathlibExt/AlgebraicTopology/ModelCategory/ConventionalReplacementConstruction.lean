/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.RelativeSmallness
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementChoiceComparisons

/-!
# Complete replacements from conventional generating sources

Uniform relative source smallness and a common strict regular source bound
produce the eligibility dictionaries for the same literal I/J families. Their
original small-object factories then construct every factor, Q/R object and
map, weak counit/unit, and weak-preservation proof. No final replacement record
is an input to this constructor. An existing caller cardinal and bottom are
retained; the existence theorem produces a new common bound only when none was
fixed by the source.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe w u v

open CategoryTheory Limits MorphismProperty CategoryTheory.SmallObject

namespace HomotopicalAlgebra.ConventionalReplacementConstruction

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
  [LocallySmall.{w} C] [HasCoproducts.{w} C] [HasIterationOfShape κ.ord.ToType C]
  (hI : UniformRelativeSourceSmallness.{w} I)
  (hJ : UniformRelativeSourceSmallness.{w} J)
  (hIκ : ∀ i : I.toSet, UniformRelativeSourceSmallness.sourceBound hI i < κ)
  (hJκ : ∀ j : J.toSet, UniformRelativeSourceSmallness.sourceBound hJ j < κ)
  (hIrlp : I.rlp = trivialFibrations C) (hJrlp : J.rlp = fibrations C)

/-- Conventional source certificates construct generation at the same original κ and bottom. -/
def generation : CofibrantGenerationData C κ where
  I := I
  J := J
  I_smallObject := isCardinalForSmallObjectArgument_of_uniform_bounds I hI κ hIκ
  J_smallObject := isCardinalForSmallObjectArgument_of_uniform_bounds J hJ κ hJκ
  I_rlp := hIrlp
  J_rlp := hJrlp

local notation "g" => generation I J hI hJ hIκ hJκ hIrlp hJrlp

/-- The construction retains the complete original generating cofibration family. -/
theorem generation_I : (g).I = I := rfl

/-- The construction retains the complete original generating trivial-cofibration family. -/
theorem generation_J : (g).J = J := rfl

/-- Both genuine original small-object factories construct complete functorial replacements. -/
def replacements : GeneratedFunctorialReplacements.Data (C := C) :=
  GeneratedFunctorialReplacements.fromGeneration g

local notation "d" => replacements I J hI hJ hIκ hJκ hIrlp hJrlp

/-- The complete chosen I factor record is the original fixed-cardinal factory. -/
theorem cofibrantFactor : (d).cofibrantFactor = (g).cofibrantFactorizationData := rfl

/-- The complete chosen J factor record is the original fixed-cardinal factory. -/
theorem fibrantFactor : (d).fibrantFactor = (g).fibrantFactorizationData := rfl

/-- Every Q object is the original I middle object at its original initial arrow. -/
theorem Q_obj (X : C) :
    (d).Q.obj X = (g).cofibrantFactorizationData.Z.obj (Arrow.mk (initial.to X)) := rfl

/-- Every R object is the original J middle object at its original terminal arrow. -/
theorem R_obj (X : C) :
    (d).R.obj X = (g).fibrantFactorizationData.Z.obj (Arrow.mk (terminal.from X)) := rfl

/-- Every Q morphism is the original algorithm on the same complete initial square. -/
theorem Q_map {X Y : C} (f : X ⟶ Y) :
    (d).Q.map f = (g).cofibrantFactorizationData.Z.map
      (Arrow.homMk (𝟙 (⊥_ C)) f (by simp [GeneratedFunctorialReplacements.initialMap])) := rfl

/-- Every R morphism is the original algorithm on the same complete terminal square. -/
theorem R_map {X Y : C} (f : X ⟶ Y) :
    (d).R.map f = (g).fibrantFactorizationData.Z.map
      (Arrow.homMk f (𝟙 (⊤_ C)) (by simp [GeneratedFunctorialReplacements.terminalMap])) := rfl

/-- The original Q factor maps recover the complete initial natural transformation. -/
theorem q_fac : (d).qInitial ≫ (d).q = GeneratedFunctorialReplacements.initialMap := (d).q_fac

/-- The original R factor maps recover the complete terminal natural transformation. -/
theorem r_fac : (d).r ≫ (d).rTerminal = GeneratedFunctorialReplacements.terminalMap := (d).r_fac

/-- The actual original weak Q counit commutes with every input morphism. -/
theorem q_naturality {X Y : C} (f : X ⟶ Y) :
    (d).Q.map f ≫ (d).q.app Y = (d).q.app X ≫ f := (d).q.naturality f

/-- The actual original weak R unit commutes with every input morphism. -/
theorem r_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (d).r.app Y = (d).r.app X ≫ (d).R.map f := (d).r.naturality f

/-- The same constructed Q counit is weak at every original object. -/
theorem q_weak (X : C) : weakEquivalences C ((d).q.app X) :=
  ((d).q_trivialFibration X).2

/-- The same constructed R unit is weak at every original object. -/
theorem r_weak (X : C) : weakEquivalences C ((d).r.app X) :=
  ((d).r_trivialCofibration X).2

/-- Q preserves every weak equivalence by the same constructed weak natural counit. -/
theorem Q_map_weak {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C ((d).Q.map f) := (d).q_map_weak f hf

/-- R preserves every weak equivalence by the same constructed weak natural unit. -/
theorem R_map_weak {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C ((d).R.map f) := (d).r_map_weak f hf

end HomotopicalAlgebra.ConventionalReplacementConstruction

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Conventional uniform source smallness constructs a common bound, literal original
families, and all complete functorial factors and replacements from those families. -/
theorem exists_replacements_of_uniform_relative_smallness
    (I J : MorphismProperty C) [I.IsSmall.{w}] [J.IsSmall.{w}]
    [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (hI : UniformRelativeSourceSmallness.{w} I)
    (hJ : UniformRelativeSourceSmallness.{w} J)
    (hIteration : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], HasIterationOfShape κ.ord.ToType C)
    (hIrlp : I.rlp = trivialFibrations C) (hJrlp : J.rlp = fibrations C) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType),
      ∃ g : CofibrantGenerationData C κ, (g).I = I ∧ (g).J = J ∧
        ∃ d : GeneratedFunctorialReplacements.Data (C := C),
          d = GeneratedFunctorialReplacements.fromGeneration g := by
  obtain ⟨κ, hκ, hb, g, hgI, hgJ⟩ :=
    exists_cofibrantGenerationData_of_uniform_relative_smallness I J hI hJ
      hIteration hIrlp hJrlp
  let : Fact κ.IsRegular := hκ
  let : OrderBot κ.ord.ToType := hb
  exact ⟨κ, hκ, hb, g, hgI, hgJ,
    GeneratedFunctorialReplacements.fromGeneration g, rfl⟩

end HomotopicalAlgebra
