/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Cycles

/-!
# Mayer–Vietoris on literal complex homology

The canonical homology functor factors through the native homotopy category.
Its factorization isomorphisms identify the distinguished-triangle sequence
with a sequence whose six objects are the literal homology objects of the
source, target biproduct, and signed-span cone. The connecting map is the
boundary whose cycle coordinates were computed in `Cycles`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- Six consecutive terms of Mayer–Vietoris on the literal homology objects. -/
def homologySequence (n : ℤ) : ComposableArrows C 5 :=
  mk₅ (HomologicalComplex.homologyMap (signedSpanMap f g) n)
    (HomologicalComplex.homologyMap (mappingCone.inr (signedSpanMap f g)) n)
    (boundary f g n)
    (HomologicalComplex.homologyMap (signedSpanMap f g) (n + 1))
    (HomologicalComplex.homologyMap (mappingCone.inr (signedSpanMap f g)) (n + 1))

/-- The native factorization isomorphisms compare all six objects and all
five maps, including the actual connecting map. -/
def homologySequenceIso (n : ℤ) : sequence f g n ≅ homologySequence f g n :=
  isoMk₅
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app X)
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app (Y ⊞ Z))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).app (obj f g))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).app X)
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).app (Y ⊞ Z))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).app (obj f g))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality
      (signedSpanMap f g))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality
      (mappingCone.inr (signedSpanMap f g)))
    (by
      change (homologicalFunctor (C := C)).homologySequenceδ
          (triangleh f g) n (n + 1) rfl ≫
            (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).hom.app X =
          (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app (obj f g) ≫
            boundary f g n
      rw [native_boundary_eq]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id])
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).hom.naturality
      (signedSpanMap f g))
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).hom.naturality
      (mappingCone.inr (signedSpanMap f g)))

/-- Exactness transports from the actual distinguished triangle. -/
theorem homologySequence_exact (n : ℤ) : (homologySequence f g n).Exact :=
  ComposableArrows.exact_of_iso (homologySequenceIso f g n) (sequence_exact f g n)

section Naturality

variable {X' Y' Z' : CochainComplex C ℤ} (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')

/-- The actual boundary is natural on the literal complex homology objects. -/
@[reassoc]
theorem boundary_naturality (n : ℤ) :
    HomologicalComplex.homologyMap (map f g f' g' a b c hf hg) n ≫ boundary f' g' n =
      boundary f g n ≫ HomologicalComplex.homologyMap a (n + 1) := by
  change ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
      (map f g f' g' a b c hf hg) ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (triangle f' g').mor₃ n (n + 1) (by omega) =
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      (triangle f g).mor₃ n (n + 1) (by omega) ≫
        ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shift (n + 1)).map a
  rw [← Functor.shiftMap_comp', ← Functor.shiftMap_comp]
  exact congrArg
    (fun t => (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      t n (n + 1) (by omega))
    (triangleMap f g f' g' a b c hf hg).comm₃

/-- A strict span map gives a morphism of the complete six-term sequence. -/
def homologySequenceMap (n : ℤ) : homologySequence f g n ⟶ homologySequence f' g' n :=
  homMk₅ (HomologicalComplex.homologyMap a n)
    (HomologicalComplex.homologyMap (targetMap b c) n)
    (HomologicalComplex.homologyMap (map f g f' g' a b c hf hg) n)
    (HomologicalComplex.homologyMap a (n + 1))
    (HomologicalComplex.homologyMap (targetMap b c) (n + 1))
    (HomologicalComplex.homologyMap (map f g f' g' a b c hf hg) (n + 1))
    (by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      rw [signedSpanMap_targetMap f g f' g' a b c hf hg])
    (by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      rw [inr_map f g f' g' a b c hf hg])
    (boundary_naturality f g f' g' a b c hf hg n)
    (by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      rw [signedSpanMap_targetMap f g f' g' a b c hf hg])
    (by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      rw [inr_map f g f' g' a b c hf hg])

end Naturality

end CochainComplex.HomotopyPushout
