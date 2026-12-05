/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductQuillen
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenBrown
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Brown invariance before the unit axiom

A left Quillen functor sends a weak map to a weak map using any supplied cofibrant Brown
factorization; its section is a cofibration, and the theorem does not require the original
endpoints to be cofibrant. Preservation at cofibrant source and target uses the stronger
endpoint theorem from `QuillenBrown`, without an additional fold-factor witness.

The tensor results use the pushout-product Quillen adjunctions in the braided closed monoidal
model-category setting and a cofibrant fixed tensor factor. Endpoint-only Brown preservation
additionally assumes both map endpoints cofibrant. These results conclude weak preservation, not
factor-data readbacks, and do not use a unit witness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v₁ v₂ u₁ u₂ v u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open scoped MonoidalCategory

namespace CategoryTheory.Adjunction.IsQuillenAdjunction

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} {adj : L ⊣ R}

/-- For a left Quillen functor `L`, a weak map `f` and its supplied cofibrant Brown
factorization `h`, conclude `WeakEquivalence (L.map f)`. The proof uses the factor maps and
the cofibration section `h.s`; the theorem does not assume cofibrancy of the original source
or target. -/
theorem map_weakEquivalence_of_cofibrantBrownFactorization
    {X Y : C} (f : X ⟶ Y) (h : CofibrantBrownFactorization f)
    [IsQuillenAdjunction adj] [WeakEquivalence f] :
    WeakEquivalence (L.map f) := by
  have hi : HomotopicalAlgebra.trivialCofibrations D (L.map h.i) :=
    (inferInstance : IsQuillenAdjunction adj).preservesTrivialCofibrations
      h.i (HomotopicalAlgebra.mem_trivialCofibrations h.i)
  have hs : HomotopicalAlgebra.trivialCofibrations D (L.map h.s) :=
    (inferInstance : IsQuillenAdjunction adj).preservesTrivialCofibrations
      h.s (HomotopicalAlgebra.mem_trivialCofibrations h.s)
  let _ : WeakEquivalence (L.map h.i) :=
    ((HomotopicalAlgebra.mem_trivialCofibrations_iff (f := L.map h.i)).mp hi).2
  let _ : WeakEquivalence (L.map h.s) :=
    ((HomotopicalAlgebra.mem_trivialCofibrations_iff (f := L.map h.s)).mp hs).2
  have hs_p : L.map h.s ≫ L.map h.p = 𝟙 (L.obj Y) := by
    rw [← L.map_comp, h.s_p, L.map_id]
  let _ : WeakEquivalence (L.map h.p) :=
    HomotopicalAlgebra.weakEquivalence_of_precomp_of_fac hs_p
  rw [← h.fac, L.map_comp]
  infer_instance

end CategoryTheory.Adjunction.IsQuillenAdjunction

namespace HomotopicalAlgebra.MonoidalPushoutProductAxiom

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- In the braided closed pushout-product model-category setting, left tensor by cofibrant `K`
sends weak `f` to a weak map using its supplied Brown factorization. No separate cofibrancy
hypothesis on the original endpoints is required by this supplied-factorization theorem. -/
theorem whiskerLeft_weakEquivalence_of_cofibrantBrownFactorization
    (K : C) [IsCofibrant K] {X Y : C} (f : X ⟶ Y)
    (h : CofibrantBrownFactorization f) [WeakEquivalence f] :
    WeakEquivalence (K ◁ f) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrantBrownFactorization
    (adj := ihom.adjunction K) f h

/-- In the braided closed pushout-product model-category setting, right tensor by cofibrant `K`
sends weak `f` to a weak map using its supplied Brown factorization and the transported
tensor adjunction, without separate cofibrancy hypotheses on the original endpoints. -/
theorem whiskerRight_weakEquivalence_of_cofibrantBrownFactorization
    {X Y : C} (f : X ⟶ Y) (K : C) [IsCofibrant K]
    (h : CofibrantBrownFactorization f) [WeakEquivalence f] :
    WeakEquivalence (f ▷ K) := by
  let _ : (tensorRightIhomAdjunction K).IsQuillenAdjunction :=
    hPP.tensorRightIhomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrantBrownFactorization
    (adj := tensorRightIhomAdjunction K) f h

/-- In the braided closed pushout-product model-category setting, left tensor by cofibrant `K`
preserves a weak map whose source and target are both cofibrant, by Quillen Brown
preservation; no unit axiom is needed. -/
theorem whiskerLeft_weakEquivalence_of_cofibrant
    (K : C) [IsCofibrant K] {X Y : C} (f : X ⟶ Y)
    [WeakEquivalence f] [IsCofibrant X] [IsCofibrant Y] :
    WeakEquivalence (K ◁ f) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant
    (adj := ihom.adjunction K) f

/-- In the braided closed pushout-product model-category setting, right tensor by cofibrant `K`
preserves a weak map with both endpoints cofibrant, using the transported Quillen adjunction
and Brown preservation. -/
theorem whiskerRight_weakEquivalence_of_cofibrant
    {X Y : C} (f : X ⟶ Y) (K : C) [IsCofibrant K]
    [WeakEquivalence f] [IsCofibrant X] [IsCofibrant Y] :
    WeakEquivalence (f ▷ K) := by
  let _ : (tensorRightIhomAdjunction K).IsQuillenAdjunction :=
    hPP.tensorRightIhomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant
    (adj := tensorRightIhomAdjunction K) f

/-- In the braided closed pushout-product model-category setting, a weak map between two
explicitly supplied cofibrant endpoints remains weak after left tensor by the explicitly
supplied cofibrant factor `K`. -/
theorem whiskerLeft_mem_weakEquivalences
    (K : C) (hK : IsCofibrant K) {X Y : C} (f : X ⟶ Y)
    (hX : IsCofibrant X) (hY : IsCofibrant Y) (hf : weakEquivalences C f) :
    weakEquivalences C (K ◁ f) := by
  let _ : IsCofibrant K := hK
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : WeakEquivalence f := (weakEquivalence_iff _).mpr hf
  let _ : WeakEquivalence (K ◁ f) := hPP.whiskerLeft_weakEquivalence_of_cofibrant K f
  exact mem_weakEquivalences _

/-- In the braided closed pushout-product model-category setting, a weak map between two
explicitly supplied cofibrant endpoints remains weak after right tensor by the explicitly
supplied cofibrant factor `K`. -/
theorem whiskerRight_mem_weakEquivalences
    {X Y : C} (f : X ⟶ Y) (K : C) (hK : IsCofibrant K)
    (hX : IsCofibrant X) (hY : IsCofibrant Y) (hf : weakEquivalences C f) :
    weakEquivalences C (f ▷ K) := by
  let _ : IsCofibrant K := hK
  let _ : IsCofibrant X := hX
  let _ : IsCofibrant Y := hY
  let _ : WeakEquivalence f := (weakEquivalence_iff _).mpr hf
  let _ : WeakEquivalence (f ▷ K) := hPP.whiskerRight_weakEquivalence_of_cofibrant f K
  exact mem_weakEquivalences _

/-- Under the pushout-product compatibility laws in a braided closed monoidal model category,
the tensor of two weak maps with all four endpoints cofibrant is weak, by factoring that
tensor into the two weak whiskers. -/
theorem tensorHom_weakEquivalence
    {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B)
    [WeakEquivalence f] [WeakEquivalence g]
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant A] [IsCofibrant B] :
    WeakEquivalence (f ⊗ₘ g) := by
  let _ : WeakEquivalence (f ▷ A) := hPP.whiskerRight_weakEquivalence_of_cofibrant f A
  let _ : WeakEquivalence (Y ◁ g) := hPP.whiskerLeft_weakEquivalence_of_cofibrant Y g
  rw [tensorHom_def]
  infer_instance

/-- Under the pushout-product laws in a braided closed monoidal model category, internal Hom
from cofibrant `K` preserves a weak map between fibrant source and target, by the associated
right Quillen functor. -/
theorem ihom_weakEquivalence_of_fibrant
    (K : C) [IsCofibrant K] {X Y : C} (f : X ⟶ Y)
    [WeakEquivalence f] [IsFibrant X] [IsFibrant Y] :
    WeakEquivalence ((ihom K).map f) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant
    (adj := ihom.adjunction K) f

end HomotopicalAlgebra.MonoidalPushoutProductAxiom
