/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Source Ext actions on the additive cokernel of an exact functor

For an additive exact functor `F : C ⥤ D`, quotient `Ext(FX,FY,n)` by the image of
`Ext(X,Y,n)`. Source Ext classes act on this additive quotient by Yoneda composition.
Composition with their images preserves the image subgroup because `F` preserves Yoneda
products. These are actions by source classes; no ideal condition on the target image is
needed, and no product of two quotient classes is defined.

An exact additive functor on the target induces a map of these cokernels and commutes
with both source actions. All category and Ext universes are independent.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD uE vE eC eD eE

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasExt.{eC} C] [HasExt.{eD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The degreewise image of the Ext map induced by an exact additive functor. -/
def image (X Y : C) (n : ℕ) : AddSubgroup (Ext.{eD} (F.obj X) (F.obj Y) n) :=
  (F.mapExtAddHom X Y n : Ext.{eC} X Y n →+
    Ext.{eD} (F.obj X) (F.obj Y) n).range

/-- The additive cokernel of the degreewise Ext map of `F`. -/
abbrev Cokernel (X Y : C) (n : ℕ) :=
  Ext.{eD} (F.obj X) (F.obj Y) n ⧸ image F X Y n

/-- Postcomposition with the image of a source class preserves the image subgroup. -/
theorem image_postcomp {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    image F X Y n ≤ (image F X Z m).comap
      ((γ.mapExactFunctor F).postcomp (F.obj X) h) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a.comp γ h, ?_⟩
  exact Ext.mapExactFunctor_comp F a γ h

/-- Precomposition with the image of a source class preserves the image subgroup. -/
theorem image_precomp {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    image F X Y n ≤ (image F W Y m).comap
      ((φ.mapExactFunctor F).precomp (F.obj Y) h) := by
  rintro x ⟨a, rfl⟩
  refine ⟨φ.comp a h, ?_⟩
  exact Ext.mapExactFunctor_comp F φ a h

/-- The right action of a source Ext class on the additive image cokernel. -/
def postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    Cokernel F X Y n →+ Cokernel F X Z m :=
  QuotientAddGroup.map (image F X Y n) (image F X Z m)
    ((γ.mapExactFunctor F).postcomp (F.obj X) h) (image_postcomp F γ h)

/-- The left action of a source Ext class on the additive image cokernel. -/
def preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    Cokernel F X Y n →+ Cokernel F W Y m :=
  QuotientAddGroup.map (image F X Y n) (image F W Y m)
    ((φ.mapExactFunctor F).precomp (F.obj Y) h) (image_precomp F φ h)

@[simp]
theorem postFromSource_mk {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m)
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    postFromSource F γ h (a : Cokernel F X Y n) =
      (a.comp (γ.mapExactFunctor F) h : Cokernel F X Z m) := rfl

@[simp]
theorem preFromSource_mk {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m)
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    preFromSource F φ h (a : Cokernel F X Y n) =
      ((φ.mapExactFunctor F).comp a h : Cokernel F W Y m) := rfl

/-- The right source action is additive in its acting class. -/
theorem postFromSource_add {X Y Z : C} {n d m : ℕ}
    (γ δ : Ext.{eC} Y Z d) (h : n + d = m) :
    postFromSource F (X := X) (γ + δ) h =
      postFromSource F (X := X) γ h + postFromSource F (X := X) δ h := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (a.comp ((γ + δ).mapExactFunctor F) h : Cokernel F X Z m) = _
  rw [Ext.mapExactFunctor_add, Ext.comp_add]
  exact (QuotientAddGroup.mk' (image F X Z m)).map_add _ _

/-- The left source action is additive in its acting class. -/
theorem preFromSource_add {W X Y : C} {d n m : ℕ}
    (φ ψ : Ext.{eC} W X d) (h : d + n = m) :
    preFromSource F (Y := Y) (φ + ψ) h =
      preFromSource F (Y := Y) φ h + preFromSource F (Y := Y) ψ h := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((φ + ψ).mapExactFunctor F).comp a h : Cokernel F W Y m) = _
  rw [Ext.mapExactFunctor_add, Ext.add_comp]
  exact (QuotientAddGroup.mk' (image F W Y m)).map_add _ _

/-- The source identity acts as the identity on the additive cokernel. -/
@[simp]
theorem postFromSource_id (X Y : C) (n : ℕ) :
    postFromSource F (Ext.mk₀ (𝟙 Y)) (add_zero n) =
      AddMonoidHom.id (Cokernel F X Y n) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (a.comp ((Ext.mk₀ (𝟙 Y)).mapExactFunctor F) (add_zero n) :
    Cokernel F X Y n) = (a : Cokernel F X Y n)
  rw [Ext.mapExactFunctor_mk₀, F.map_id, Ext.comp_mk₀_id]

/-- The source identity acts as the identity from the other endpoint as well. -/
@[simp]
theorem preFromSource_id (X Y : C) (n : ℕ) :
    preFromSource F (Ext.mk₀ (𝟙 X)) (zero_add n) =
      AddMonoidHom.id (Cokernel F X Y n) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((Ext.mk₀ (𝟙 X)).mapExactFunctor F).comp a (zero_add n) :
    Cokernel F X Y n) = (a : Cokernel F X Y n)
  rw [Ext.mapExactFunctor_mk₀, F.map_id, Ext.mk₀_id_comp]

/-- Successive right source actions compose by the source Yoneda product. -/
theorem postFromSource_comp {X Y Z T : C} {n d e : ℕ}
    (γ : Ext.{eC} Y Z d) (δ : Ext.{eC} Z T e) :
    (postFromSource F (X := X) δ (n := n + d) rfl).comp
      (postFromSource F (X := X) γ (n := n) rfl) =
        postFromSource F (X := X) (γ.comp δ rfl) (Nat.add_assoc n d e).symm := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((a.comp (γ.mapExactFunctor F) rfl).comp (δ.mapExactFunctor F) rfl :
      Cokernel F X T ((n + d) + e)) = _
  rw [Ext.mapExactFunctor_comp]
  exact congrArg (fun z => (z : Cokernel F X T ((n + d) + e)))
    (Ext.comp_assoc a (γ.mapExactFunctor F) (δ.mapExactFunctor F) rfl rfl rfl)

/-- Successive left source actions compose in their contravariant endpoint order. -/
theorem preFromSource_comp {V W X Y : C} {n d e : ℕ}
    (φ : Ext.{eC} W X d) (ψ : Ext.{eC} V W e) :
    (preFromSource F (Y := Y) ψ (n := d + n) rfl).comp
      (preFromSource F (Y := Y) φ (n := n) rfl) =
        preFromSource F (Y := Y) (ψ.comp φ rfl) (Nat.add_assoc e d n) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((ψ.mapExactFunctor F).comp ((φ.mapExactFunctor F).comp a rfl) rfl :
      Cokernel F V Y (e + (d + n))) = _
  rw [Ext.mapExactFunctor_comp]
  exact congrArg (fun z => (z : Cokernel F V Y (e + (d + n))))
    (Ext.comp_assoc (ψ.mapExactFunctor F) (φ.mapExactFunctor F) a rfl rfl
      (Nat.add_assoc e d n)).symm

/-- The source actions at the two endpoints commute with the graded index associator. -/
theorem pre_postFromSource {W X Y Z : C} {d n e : ℕ}
    (φ : Ext.{eC} W X d) (γ : Ext.{eC} Y Z e) :
    (postFromSource F γ (n := d + n) rfl).comp (preFromSource F φ (n := n) rfl) =
      (preFromSource F φ (Nat.add_assoc d n e).symm).comp
        (postFromSource F γ (n := n) rfl) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((φ.mapExactFunctor F).comp a rfl).comp (γ.mapExactFunctor F) rfl :
      Cokernel F W Z ((d + n) + e)) = _
  exact congrArg (fun z => (z : Cokernel F W Z ((d + n) + e)))
    (Ext.comp_assoc (φ.mapExactFunctor F) a (γ.mapExactFunctor F) rfl rfl rfl)

section TargetFunctor

variable {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{eE} E]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- An exact additive target functor maps the image subgroup into the composite image. -/
theorem image_mapExactFunctor (X Y : C) (n : ℕ) :
    image F X Y n ≤ (image (F ⋙ H) X Y n).comap (H.mapExtAddHom (F.obj X) (F.obj Y) n) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  exact Ext.comp_mapExactFunctor a F H

/-- The map of image cokernels induced by an exact additive functor on the target. -/
def mapTarget (X Y : C) (n : ℕ) : Cokernel F X Y n →+ Cokernel (F ⋙ H) X Y n :=
  QuotientAddGroup.map (image F X Y n) (image (F ⋙ H) X Y n)
    (H.mapExtAddHom (F.obj X) (F.obj Y) n) (image_mapExactFunctor F H X Y n)

@[simp]
theorem mapTarget_mk (X Y : C) (n : ℕ) (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    mapTarget F H X Y n (a : Cokernel F X Y n) =
      (a.mapExactFunctor H : Cokernel (F ⋙ H) X Y n) := rfl

/-- Target coefficient change commutes with the right source action. -/
theorem mapTarget_postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (mapTarget F H X Z m).comp (postFromSource F γ h) =
      (postFromSource (F ⋙ H) γ h).comp (mapTarget F H X Y n) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((a.comp (γ.mapExactFunctor F) h).mapExactFunctor H :
      Cokernel (F ⋙ H) X Z m) = _
  rw [Ext.mapExactFunctor_comp, Ext.comp_mapExactFunctor]

/-- Target coefficient change commutes with the left source action. -/
theorem mapTarget_preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (mapTarget F H W Y m).comp (preFromSource F φ h) =
      (preFromSource (F ⋙ H) φ h).comp (mapTarget F H X Y n) := by
  apply DFunLike.ext; intro q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((φ.mapExactFunctor F).comp a h).mapExactFunctor H :
      Cokernel (F ⋙ H) W Y m) = _
  rw [Ext.mapExactFunctor_comp, Ext.comp_mapExactFunctor]

end TargetFunctor

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
