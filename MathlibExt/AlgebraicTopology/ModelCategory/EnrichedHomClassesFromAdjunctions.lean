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

universe uV vV uC vC uD vD

open CategoryTheory MorphismProperty MonoidalCategory

namespace HomotopicalAlgebra.EnrichedHomClassesFromAdjunctions

section Lifting

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- The original all-arrow adjunction lifting equivalence earns right trivial fibrations. -/
theorem right_trivialFibration (adj : L ⊣ R)
    (hL : ∀ {X X' : C} (i : X ⟶ X'), cofibrations C i → cofibrations D (L.map i))
    {Y Y' : D} (p : Y ⟶ Y') (hp : trivialFibrations D p) :
    trivialFibrations C (R.map p) := by
  rw [← rlp_eq_of_wfs (cofibrations C) (trivialFibrations C)]
  intro X X' i hi
  exact (adj.hasLiftingProperty_iff i p).mp
    (hasLiftingProperty_of_wfs (L.map i) p (hL i hi) hp)

end Lifting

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
    exact right_trivialFibration (d.cotensorAdj Y)
      (fun k hk => d.cotensorCof Y k hk) i.op hi
  target := by
    intro X hX Y Y' p hP hWp
    change trivialFibrations V ((eCoyoneda V X).map p)
    exact right_trivialFibration (d.tensorAdj X)
      (fun k hk => d.tensorCof X k hk) p ⟨mem_fibrations p, mem_weakEquivalences p⟩

/-- The actual tensor/cotensor data therefore produce the complete chosen localized Hom functor. -/
def derived (d : PointsetData (V := V) (C := C))
    (qc : CofibrantReplacementData (C := C)) (rc : FibrantReplacementData (C := C)) :
    (weakEquivalences C).Localizationᵒᵖ ⥤ (weakEquivalences C).Localization ⥤
      (weakEquivalences V).Localization :=
  ChosenEnrichedHomLocalization.derived qc rc (compatibility d)

end HomotopicalAlgebra.EnrichedHomClassesFromAdjunctions
