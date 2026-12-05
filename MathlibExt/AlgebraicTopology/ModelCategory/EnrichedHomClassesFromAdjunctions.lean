/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenEnrichedHomLocalization
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenAdjunction
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite

/-!
# Full enriched Hom classes from original tensor and cotensor adjunctions

The original adjunction lifting equivalence and the model weak factorization
systems turn left-adjoint cofibration preservation into full Hom trivial-
fibration preservation. Applying this to the actual tensor/Hom and dual
cotensor/Hom adjunctions constructs the two class conditions used by the
chosen enriched Hom localization. No weak-Hom or localized-Hom outcome is
an input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MorphismProperty MonoidalCategory

namespace HomotopicalAlgebra.EnrichedHomClassesFromAdjunctions

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

/-- Original pointset tensor/cotensor adjunctions and their left cofibration conditions.
The left conditions are the fixed-object branches of pushout-product compatibility. -/
structure PointsetData where
  /-- The literal tensor functor for each original coefficient object. -/
  tensor (X : C) : V ⥤ C
  /-- The original full tensor/Hom adjunction. -/
  tensorAdj (X : C) : tensor X ⊣ eCoyoneda V X
  /-- The literal dual cotensor functor for each original target object. -/
  cotensor (Y : C) : V ⥤ Cᵒᵖ
  /-- The original full dual cotensor/Hom adjunction. -/
  cotensorAdj (Y : C) : cotensor Y ⊣ (eHomFunctor V C).flip.obj Y
  /-- Tensoring by a cofibrant object preserves the original coefficient cofibrations. -/
  tensorCof (X : C) [IsCofibrant X] {M M' : V} (i : M ⟶ M')
      (hi : cofibrations V i) : cofibrations C ((tensor X).map i)
  /-- The dual cotensor left adjoint has the original cofibration condition at fibrant targets. -/
  cotensorCof (Y : C) [IsFibrant Y] {M M' : V} (i : M ⟶ M')
      (hi : cofibrations V i) : cofibrations Cᵒᵖ ((cotensor Y).map i)

/-- Both full Hom class conditions are constructed from the original adjunctions and WFS. -/
theorem compatibility (d : PointsetData (V := V) (C := C)) :
    ChosenEnrichedHomLocalization.HomClassCompatibility (V := V) (C := C) where
  source := by
    intro Y hY X X' i hI hWi
    have hi : trivialFibrations Cᵒᵖ i.op := by
      rw [trivialFibrations_op]
      change trivialCofibrations C i
      exact ⟨mem_cofibrations i, mem_weakEquivalences i⟩
    change trivialFibrations V (((eHomFunctor V C).flip.obj Y).map i.op)
    exact (d.cotensorAdj Y).preservesTrivialFibrations_of_preservesCofibrations
      (fun _ _ k hk => d.cotensorCof Y k hk) i.op hi
  target := by
    intro X hX Y Y' p hP hWp
    change trivialFibrations V ((eCoyoneda V X).map p)
    exact (d.tensorAdj X).preservesTrivialFibrations_of_preservesCofibrations
      (fun _ _ k hk => d.tensorCof X k hk) p ⟨mem_fibrations p, mem_weakEquivalences p⟩

end HomotopicalAlgebra.EnrichedHomClassesFromAdjunctions
