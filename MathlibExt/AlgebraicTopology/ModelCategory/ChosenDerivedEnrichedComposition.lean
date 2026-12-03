/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.BifibrantEnrichedHomComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions
public import MathlibExt.CategoryTheory.Enriched.HomFamilyTransport

/-!
# Composition and units on the full chosen derived enriched Hom

The original RQ objects are bifibrant. Base change along the actual lax
monoidal weak projection gives their full enriched composition and units.
The comparison with the chosen Q/R derived Hom is constructed from the
original replacement maps and the localization universal property. Transport
through this earned comparison constructs the derived enrichment and proves
its unit and associativity laws, with full arbitrary-parameter composition.

The monoidal localization and its lax monoidal projection are separate
producer requirements. They are not consequences of the Hom inversion proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.ChosenDerivedEnrichedComposition

open BifibrantEnrichedHomComparison
open ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  [MonoidalCategory (weakEquivalences V).Localization]
  [(weakEquivalences V).Q.LaxMonoidal]
  (qc : CofibrantReplacementData (C := C))
  (rc : FibrantReplacementData (C := C))

/-- The actual original object behind a canonical source localization object. -/
def sourceObject (X : (weakEquivalences C).Localization) : C := by
  rcases X with ⟨⟨X⟩⟩
  exact X

/-- The same original RQ object in the actual scalar base-change enrichment. -/
def baseObject (X : (weakEquivalences C).Localization) :
    TransportEnrichment (weakEquivalences V).Q C :=
  (bifibrant qc rc).obj (sourceObject X)

/-- Base change of the original enrichment constructs composition and units on RQ objects. -/
@[instance_reducible]
def baseEnrichment : EnrichedCategory (weakEquivalences V).Localization
    (weakEquivalences C).Localization where
  Hom X Y := baseObject (V := V) qc rc X ⟶[(weakEquivalences V).Localization]
    baseObject (V := V) qc rc Y
  id X := eId (weakEquivalences V).Localization (baseObject (V := V) qc rc X)
  comp X Y Z := eComp (weakEquivalences V).Localization
    (baseObject (V := V) qc rc X) (baseObject (V := V) qc rc Y) (baseObject (V := V) qc rc Z)
  id_comp X Y := e_id_comp (weakEquivalences V).Localization
    (baseObject (V := V) qc rc X) (baseObject (V := V) qc rc Y)
  comp_id X Y := e_comp_id (weakEquivalences V).Localization
    (baseObject (V := V) qc rc X) (baseObject (V := V) qc rc Y)
  assoc W X Y Z := e_assoc (weakEquivalences V).Localization
    (baseObject (V := V) qc rc W) (baseObject (V := V) qc rc X)
    (baseObject (V := V) qc rc Y) (baseObject (V := V) qc rc Z)

/-- The full Hom comparison is earned from original q/r maps and actual bifunctor localization. -/
def homIso (h : HomClassCompatibility (V := V) (C := C))
    (X Y : (weakEquivalences C).Localization) :
    ((ChosenEnrichedHomLocalization.derived qc rc h).obj (op X)).obj Y ≅
      (weakEquivalences V).Q.obj
        ((bifibrant qc rc).obj (sourceObject X) ⟶[V]
          (bifibrant qc rc).obj (sourceObject Y)) := by
  rcases X with ⟨⟨X⟩⟩
  rcases Y with ⟨⟨Y⟩⟩
  exact ((BifibrantEnrichedHomComparison.derivedIso qc rc h).symm.app
      (op ((weakEquivalences C).Q.obj X))).app ((weakEquivalences C).Q.obj Y) ≪≫
    ((Localization.Lifting₂.iso (weakEquivalences C).Q.op (weakEquivalences C).Q
      (weakEquivalences C).op (weakEquivalences C)
      (BifibrantEnrichedHomComparison.raw qc rc)
      (BifibrantEnrichedHomComparison.derived qc rc h)).app (op X)).app Y

/-- The full chosen derived Hom enrichment is constructed, including its units and associativity. -/
@[instance_reducible]
def enrichment (h : HomClassCompatibility (V := V) (C := C)) :
    EnrichedCategory (weakEquivalences V).Localization (weakEquivalences C).Localization := by
  let : EnrichedCategory (weakEquivalences V).Localization
      (weakEquivalences C).Localization := baseEnrichment (V := V) qc rc
  exact Enriched.HomFamilyTransport.transport
    (fun X Y => ((ChosenEnrichedHomLocalization.derived qc rc h).obj (op X)).obj Y)
    (homIso qc rc h)

/-- The derived unit retains the original enriched identity and the earned full Hom comparison. -/
theorem identity_formula (h : HomClassCompatibility (V := V) (C := C))
    (X : (weakEquivalences C).Localization) :
    @eId (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
        (enrichment qc rc h) X =
      Functor.LaxMonoidal.ε (weakEquivalences V).Q ≫
        (weakEquivalences V).Q.map (eId V ((bifibrant qc rc).obj (sourceObject X))) ≫
          (homIso qc rc h X X).inv := by
  change eId (weakEquivalences V).Localization (baseObject (V := V) qc rc X) ≫
      (homIso qc rc h X X).inv = _
  rw [TransportEnrichment.eId_eq]
  exact Category.assoc _ _ _

/-- Derived composition retains the entire original tensor of Hom objects and original eComp. -/
theorem composition_formula (h : HomClassCompatibility (V := V) (C := C))
    (X Y Z : (weakEquivalences C).Localization) :
    @eComp (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
        (enrichment qc rc h) X Y Z =
      ((homIso qc rc h X Y).hom ⊗ₘ (homIso qc rc h Y Z).hom) ≫
        Functor.LaxMonoidal.μ (weakEquivalences V).Q _ _ ≫
          (weakEquivalences V).Q.map
            (eComp V ((bifibrant qc rc).obj (sourceObject X))
              ((bifibrant qc rc).obj (sourceObject Y))
              ((bifibrant qc rc).obj (sourceObject Z))) ≫
                (homIso qc rc h X Z).inv := by
  change ((homIso qc rc h X Y).hom ⊗ₘ (homIso qc rc h Y Z).hom) ≫
      eComp (weakEquivalences V).Localization
        (baseObject (V := V) qc rc X) (baseObject (V := V) qc rc Y)
          (baseObject (V := V) qc rc Z) ≫
          (homIso qc rc h X Z).inv = _
  rw [TransportEnrichment.eComp_eq]
  simp only [baseObject, Category.assoc]

/-- The same original full composition formula holds for every pair of localized parameters. -/
theorem parameter_composition (h : HomClassCompatibility (V := V) (C := C))
    (X Y Z : (weakEquivalences C).Localization)
    (M N : (weakEquivalences V).Localization)
    (a : M ⟶ ((ChosenEnrichedHomLocalization.derived qc rc h).obj (op X)).obj Y)
    (b : N ⟶ ((ChosenEnrichedHomLocalization.derived qc rc h).obj (op Y)).obj Z) :
    (a ⊗ₘ b) ≫
        @eComp (weakEquivalences V).Localization _ _ (weakEquivalences C).Localization
          (enrichment qc rc h) X Y Z =
      ((a ≫ (homIso qc rc h X Y).hom) ⊗ₘ (b ≫ (homIso qc rc h Y Z).hom)) ≫
        Functor.LaxMonoidal.μ (weakEquivalences V).Q _ _ ≫
          (weakEquivalences V).Q.map
            (eComp V ((bifibrant qc rc).obj (sourceObject X))
              ((bifibrant qc rc).obj (sourceObject Y))
              ((bifibrant qc rc).obj (sourceObject Z))) ≫
                (homIso qc rc h X Z).inv := by
  rw [composition_formula, tensorHom_comp_tensorHom_assoc]

/-- Actual tensor/cotensor and class data produce the same constructed enriched composition. -/
@[instance_reducible]
def fromPointset (d : EnrichedHomClassesFromAdjunctions.PointsetData (V := V) (C := C)) :
    EnrichedCategory (weakEquivalences V).Localization (weakEquivalences C).Localization :=
  enrichment qc rc (EnrichedHomClassesFromAdjunctions.compatibility d)

end HomotopicalAlgebra.ChosenDerivedEnrichedComposition
