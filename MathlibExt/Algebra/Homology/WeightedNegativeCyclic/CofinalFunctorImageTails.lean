/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageCompletion
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails

/-!
# Coefficient maps on cofinally indexed u-adic kernels

An additive coefficient functor sends each original u-adic tail into the
kernel of the corresponding projection from the mapped cofinal column
limit. This map uses the actual completion comparison and remains defined
when the coefficient functor preserves neither kernels nor the column limit.

These kernel maps commute with deeper-tail inclusions, transformations of
the cofinal indices, and normalized maps of the mixed models. The target
kernels are formed after taking the mapped cochain limit; they are not
identified with the images of the original kernels.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageTails

variable {R : Type u} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  (Φ : ModuleCat.{u} R ⥤ D) [Φ.Additive]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)
local notation "A" => CofinalFunctorImageCompletion.tower Φ M ι

def limitTail (n : ℕᵒᵖ) : CochainComplex D ℤ := kernel (limit.π A n)

def map (n : ℕᵒᵖ) :
    F.obj (ColumnTails.tail M (CofinalColumnLimit.width ι n)) ⟶ limitTail Φ M ι n :=
  kernel.lift _
    (F.map (ColumnTails.inclusion M (CofinalColumnLimit.width ι n)) ≫
      CofinalFunctorImageCompletion.strictMap Φ M ι) (by
        rw [Category.assoc, CofinalFunctorImageCompletion.strictMap_projection,
          ← F.map_comp, ColumnTails.inclusion_projection, F.map_zero])

@[reassoc (attr := simp)]
theorem map_inclusion (n : ℕᵒᵖ) :
    map Φ M ι n ≫ kernel.ι (limit.π A n) =
      F.map (ColumnTails.inclusion M (CofinalColumnLimit.width ι n)) ≫
        CofinalFunctorImageCompletion.strictMap Φ M ι :=
  kernel.lift_ι _ _ _

def bonding {n m : ℕᵒᵖ} (a : n ⟶ m) :
    limitTail Φ M ι n ⟶ limitTail Φ M ι m :=
  kernel.map _ _ (𝟙 _) (A.map a) (by
    simpa only [Category.id_comp] using limit.w A a)

@[reassoc (attr := simp)]
theorem bonding_inclusion {n m : ℕᵒᵖ} (a : n ⟶ m) :
    bonding Φ M ι a ≫ kernel.ι (limit.π A m) = kernel.ι (limit.π A n) := by
  rw [bonding, kernel.map, kernel.lift_ι, Category.comp_id]

@[simp]
theorem bonding_id (n : ℕᵒᵖ) : bonding Φ M ι (𝟙 n) = 𝟙 (limitTail Φ M ι n) := by
  apply (cancel_mono (kernel.ι (limit.π A n))).1
  simp only [bonding_inclusion, Category.id_comp]

theorem bonding_comp {n m k : ℕᵒᵖ} (a : n ⟶ m) (b : m ⟶ k) :
    bonding Φ M ι a ≫ bonding Φ M ι b = bonding Φ M ι (a ≫ b) := by
  apply (cancel_mono (kernel.ι (limit.π A k))).1
  simp only [Category.assoc, bonding_inclusion]

/-- Coefficient-image tails retain the original deeper-tail inclusions. -/
@[reassoc]
theorem map_bonding {n m : ℕᵒᵖ} (a : n ⟶ m) :
    map Φ M ι n ≫ bonding Φ M ι a =
      F.map (ColumnTails.tailBonding M (leOfHom (ι.map a).unop)) ≫ map Φ M ι m := by
  apply (cancel_mono (kernel.ι (limit.π A m))).1
  simp only [Category.assoc, bonding_inclusion, map_inclusion]
  rw [← Category.assoc, ← F.map_comp, ColumnTails.tailBonding_inclusion]

variable {κ : ℕᵒᵖ ⥤ ℕᵒᵖ} [κ.Initial] (a : ι ⟶ κ)

def indexMap (n : ℕᵒᵖ) : limitTail Φ M ι n ⟶ limitTail Φ M κ n :=
  kernel.map _ _
    (limMap (Functor.whiskerRight a (ColumnTower.tower M ⋙ F)))
    (F.map ((ColumnTower.tower M).map (a.app n)))
    (limMap_π (Functor.whiskerRight a (ColumnTower.tower M ⋙ F)) n).symm

@[reassoc (attr := simp)]
theorem indexMap_inclusion (n : ℕᵒᵖ) :
    indexMap Φ M ι a n ≫
        kernel.ι (limit.π (CofinalFunctorImageCompletion.tower Φ M κ) n) =
      kernel.ι (limit.π A n) ≫
        limMap (Functor.whiskerRight a (ColumnTower.tower M ⋙ F)) :=
  kernel.lift_ι _ _ _

/-- An index transformation sends a deeper original tail to its corresponding image kernel. -/
@[reassoc]
theorem map_index (n : ℕᵒᵖ) :
    map Φ M ι n ≫ indexMap Φ M ι a n =
      F.map (ColumnTails.tailBonding M (leOfHom (a.app n).unop)) ≫ map Φ M κ n := by
  apply (cancel_mono (kernel.ι
    (limit.π (CofinalFunctorImageCompletion.tower Φ M κ) n))).1
  simp only [Category.assoc, indexMap_inclusion, map_inclusion_assoc, map_inclusion]
  rw [CofinalFunctorImageCompletion.strictMap_index]
  rw [← ColumnTails.tailBonding_inclusion M (leOfHom (a.app n).unop),
    F.map_comp, Category.assoc]

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

def modelMap (n : ℕᵒᵖ) : limitTail Φ M ι n ⟶ limitTail Φ N ι n :=
  kernel.map _ _
    (limMap (Functor.whiskerLeft ι
      (Functor.whiskerRight (ColumnTower.map M N f g hg) F)))
    (F.map (ColumnMaps.map f M N g hg (CofinalColumnLimit.width ι n)))
    (limMap_π (Functor.whiskerLeft ι
      (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) n).symm

@[reassoc (attr := simp)]
theorem modelMap_inclusion (n : ℕᵒᵖ) :
    modelMap Φ M ι N f g hg n ≫
        kernel.ι (limit.π (CofinalFunctorImageCompletion.tower Φ N ι) n) =
      kernel.ι (limit.π A n) ≫
        limMap (Functor.whiskerLeft ι
          (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) :=
  kernel.lift_ι _ _ _

/-- Normalized mixed-model maps commute with the same coefficient-image u-adic kernels. -/
@[reassoc]
theorem map_model (n : ℕᵒᵖ) :
    map Φ M ι n ≫ modelMap Φ M ι N f g hg n =
      F.map (ColumnTails.coefficientMap M N f g hg (CofinalColumnLimit.width ι n)) ≫
        map Φ N ι n := by
  apply (cancel_mono (kernel.ι
    (limit.π (CofinalFunctorImageCompletion.tower Φ N ι) n))).1
  simp only [Category.assoc, modelMap_inclusion, map_inclusion_assoc, map_inclusion]
  rw [CofinalFunctorImageCompletion.strictMap_model]
  rw [← Category.assoc, ← F.map_comp,
    ← ColumnTails.coefficientMap_inclusion M N f g hg (CofinalColumnLimit.width ι n),
    F.map_comp, Category.assoc]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageTails
