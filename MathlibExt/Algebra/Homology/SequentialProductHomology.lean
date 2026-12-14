/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialComplexRoos
public import MathlibExt.Algebra.Homology.ExactLimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact countable products and the original homology Roos difference

Exactness is required only for products indexed by `Discrete ℕ`. It gives the
canonical product-homology isomorphism. Its projections identify the homology
map of the original Roos difference with the actual difference of the stage
homology tower, retaining the identity-minus-shift sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  {ι : Type w} {c : ComplexShape ι}

attribute [local instance] complexCountableProductsForRoos

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local instance discreteProductLimit_additive :
    (lim (J := Discrete ℕ) (C := C)).Additive where
  map_add {F G} {α β} := by
    change limMap (α + β) = limMap α + limMap β
    apply limit.hom_ext
    intro j
    rw [Preadditive.add_comp, limMap_π, limMap_π, limMap_π]
    change limit.π F j ≫ (α.app j + β.app j) =
      limit.π F j ≫ α.app j + limit.π F j ≫ β.app j
    exact Preadditive.comp_add _ _ _

local instance discreteProductLimit_preservesHomology :
    (lim (J := Discrete ℕ) (C := C)).PreservesHomology :=
  ((Functor.exact_tfae (lim (J := Discrete ℕ) (C := C))).out 4 3).mp
    ⟨inferInstance, inferInstance⟩

local instance homology_preservesCountableProducts (i : ι) :
    PreservesLimitsOfShape (Discrete ℕ) (homologyFunctor C c i) :=
  homologyFunctor_preservesLimitsOfShape (J := Discrete ℕ) i

/-- Exact countable products give the canonical homology chart of the
original tower product. -/
def sequentialProductHomologyIso (T : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) :
    (sequentialProduct T).homology i ≅ sequentialProduct (T ⋙ homologyFunctor C c i) :=
  PreservesProduct.iso (homologyFunctor C c i) (fun n : ℕ => T.obj (Opposite.op n))

/-- Every canonical product-homology projection is the original complex
product projection on homology. -/
@[reassoc (attr := simp)]
theorem sequentialProductHomologyIso_hom_π
    (T : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) (n : ℕ) :
    (sequentialProductHomologyIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (Opposite.op n)).homology i) n =
      homologyMap (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n) i := by
  exact piComparison_comp_π (homologyFunctor C c i)
    (fun n : ℕ => T.obj (Opposite.op n)) n

/-- The canonical product chart identifies homology of the original
complex difference with the identity-minus-shift difference on stage homology. -/
@[reassoc]
theorem sequentialProductHomologyIso_difference
    (T : ℕᵒᵖ ⥤ HomologicalComplex C c) (i : ι) :
    homologyMap (sequentialDifference T) i ≫ (sequentialProductHomologyIso T i).hom =
      (sequentialProductHomologyIso T i).hom ≫
        sequentialDifference (T ⋙ homologyFunctor C c i) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialProductHomologyIso_hom_π, sequentialDifference_π]
  rw [← homologyMap_comp, sequentialDifference_π]
  change (homologyFunctor C c i).map
      (Pi.π (fun n : ℕ => T.obj (Opposite.op n)) n -
        Pi.π (fun n : ℕ => T.obj (Opposite.op n)) (n + 1) ≫
          T.map (homOfLE (Nat.le_succ n)).op) = _
  rw [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub,
    sequentialProductHomologyIso_hom_π, sequentialProductHomologyIso_hom_π_assoc]

/-- Actual tower morphisms commute with the canonical product-homology charts. -/
@[reassoc]
theorem sequentialProductHomologyIso_naturality
    {T U : ℕᵒᵖ ⥤ HomologicalComplex C c} (α : T ⟶ U) (i : ι) :
    homologyMap (sequentialProductMap α) i ≫ (sequentialProductHomologyIso U i).hom =
      (sequentialProductHomologyIso T i).hom ≫
        sequentialProductMap (Functor.whiskerRight α (homologyFunctor C c i)) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialProductHomologyIso_hom_π,
    sequentialProductMap_π, sequentialProductHomologyIso_hom_π_assoc]
  rw [← homologyMap_comp, sequentialProductMap_π, homologyMap_comp]

end HomologicalComplex
