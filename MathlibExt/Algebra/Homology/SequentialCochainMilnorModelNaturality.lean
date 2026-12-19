/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModels

/-!
# Naturality on original sequential cochain limit models

The actual map between two specified original limiting points is the
native lift of the original source cone followed by the tower map. Its
projection equations prove compatibility with the earned chosen-limit
comparisons. Thus the original-point Milnor maps are natural without a
supplied model isomorphism or a compatibility assumption on the chosen
degreewise sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} [HasLimit T] [HasLimit U]
  (α : T ⟶ U) (c : Cone T) (hc : IsLimit c) (d : Cone U) (hd : IsLimit d)

local instance sequentialMilnorModelNaturalityHasLimit (A : ℕᵒᵖ ⥤ C) : HasLimit A :=
  hasLimit_of_sequential_product_and_kernel A

/-- The original model map is the native lift of the original mapped cone. -/
def sequentialCochainOriginalLimitMap : c.pt ⟶ d.pt :=
  hd.lift (Cone.mk c.pt (c.π ≫ α))

/-- The actual model map retains every original projection square. -/
@[reassoc (attr := simp)]
theorem sequentialCochainOriginalLimitMap_π (k : ℕ) :
    sequentialCochainOriginalLimitMap α c d hd ≫ d.π.app (op k) =
      c.π.app (op k) ≫ α.app (op k) :=
  hd.fac (Cone.mk c.pt (c.π ≫ α)) (op k)

/-- The original model map commutes with the earned native limit comparisons. -/
@[reassoc]
theorem sequentialCochainOriginalLimitMap_chosen :
    sequentialCochainOriginalLimitMap α c d hd ≫
        (sequentialCochainOriginalLimitIso U d hd).hom =
      (sequentialCochainOriginalLimitIso T c hc).hom ≫ limMap α := by
  apply limit.hom_ext
  rintro ⟨k⟩
  rw [Category.assoc, sequentialCochainOriginalLimitIso_hom_π,
    sequentialCochainOriginalLimitMap_π, Category.assoc, limMap_π,
    ← Category.assoc, sequentialCochainOriginalLimitIso_hom_π]

/-- The inverse comparison square is earned from the original projection equations. -/
@[reassoc]
theorem sequentialCochainOriginalLimitMap_chosen_inv :
    limMap α ≫ (sequentialCochainOriginalLimitIso U d hd).inv =
      (sequentialCochainOriginalLimitIso T c hc).inv ≫
        sequentialCochainOriginalLimitMap α c d hd := by
  apply (cancel_mono (sequentialCochainOriginalLimitIso U d hd).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialCochainOriginalLimitMap_chosen, Iso.inv_hom_id_assoc]

variable
  (s : ∀ (k : ℕ) (i : ℤ), (T.obj (op k)).X i ⟶ (T.obj (op (k + 1))).X i)
  (hs : ∀ (k : ℕ) (i : ℤ),
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)
  (t : ∀ (k : ℕ) (i : ℤ), (U.obj (op k)).X i ⟶ (U.obj (op (k + 1))).X i)
  (ht : ∀ (k : ℕ) (i : ℤ),
    t k i ≫ (U.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

/-- The original model's first Milnor map is natural for the actual
lim¹ map and the actual original limiting-point map. -/
@[reassoc]
theorem sequentialCochainMilnorOriginal_left_naturality (n : ℤ) :
    sequentialLimOneMap
        (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1))) ≫
        (sequentialCochainMilnorOriginal U t ht d hd n).f =
      (sequentialCochainMilnorOriginal T s hs c hc n).f ≫
        homologyMap (sequentialCochainOriginalLimitMap α c d hd) n := by
  have hInv : homologyMap (limMap α) n ≫
      homologyMap (sequentialCochainOriginalLimitIso U d hd).inv n =
    homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n ≫
      homologyMap (sequentialCochainOriginalLimitMap α c d hd) n := by
    simpa only [homologyMap_comp] using
      congrArg (fun f => homologyMap f n)
        (sequentialCochainOriginalLimitMap_chosen_inv α c hc d hd)
  change _ ≫ ((sequentialCochainMilnor U t ht n).f ≫
      homologyMap (sequentialCochainOriginalLimitIso U d hd).inv n) =
    ((sequentialCochainMilnor T s hs n).f ≫
      homologyMap (sequentialCochainOriginalLimitIso T c hc).inv n) ≫ _
  rw [← Category.assoc, sequentialCochainMilnor_left_naturality s hs t ht,
    Category.assoc, hInv, ← Category.assoc]

/-- The original model's last Milnor map is natural, as verified on
every original homology limit projection. -/
@[reassoc]
theorem sequentialCochainMilnorOriginal_right_naturality (n : ℤ) :
    homologyMap (sequentialCochainOriginalLimitMap α c d hd) n ≫
        (sequentialCochainMilnorOriginal U t ht d hd n).g =
      (sequentialCochainMilnorOriginal T s hs c hc n).g ≫
        limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n)) := by
  apply limit.hom_ext
  rintro ⟨k⟩
  simp only [Category.assoc, limMap_π, sequentialCochainMilnorOriginal_g_π,
    sequentialCochainMilnorOriginal_g_π_assoc, Functor.whiskerRight_app]
  rw [← homologyMap_comp, sequentialCochainOriginalLimitMap_π, homologyMap_comp]

/-- The original modeled Milnor morphism retains the actual lim¹,
original limiting-point and homology-limit maps. -/
def sequentialCochainMilnorOriginalMap (n : ℤ) :
    sequentialCochainMilnorOriginal T s hs c hc n ⟶
      sequentialCochainMilnorOriginal U t ht d hd n where
  τ₁ := sequentialLimOneMap
    (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) (n - 1)))
  τ₂ := homologyMap (sequentialCochainOriginalLimitMap α c d hd) n
  τ₃ := limMap (Functor.whiskerRight α (homologyFunctor C (ComplexShape.up ℤ) n))
  comm₁₂ := sequentialCochainMilnorOriginal_left_naturality α c hc d hd s hs t ht n
  comm₂₃ := sequentialCochainMilnorOriginal_right_naturality α c hc d hd s hs t ht n

end HomologicalComplex
