/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernel

/-!
# Coefficient transformations and mixed Ext-image cokernels

For a natural transformation `α : F ⟶ G` of exact additive functors, postcomposition
with `α_Y` and precomposition with `α_X` give the same source image in `Ext(FX,GY,n)`.
Quotienting by this image gives a cospan from the cokernels for `F` and `G`.
The left source action uses `F`, the right source action uses `G`, and both cospan maps
commute with these actions.

A coefficient transformation need not preserve the image in `Ext(FX,FY,n)` itself.
The mixed image is constructed from its actual components; no invertibility or
target-ideal assumption is imposed.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasExt.{eC} C] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G)

/-- The common image of source classes in the mixed endpoint group `Ext(FX,GY,n)`. -/
def mixedImage (X Y : C) (n : ℕ) : AddSubgroup (Ext.{eD} (F.obj X) (G.obj Y) n) :=
  (((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n)).comp
    (F.mapExtAddHom X Y n : Ext.{eC} X Y n →+
      Ext.{eD} (F.obj X) (F.obj Y) n)).range

/-- The mixed image is also obtained by precomposing the source image for `G`. -/
theorem mixedImage_eq_precomp (X Y : C) (n : ℕ) :
    mixedImage α X Y n =
      (((Ext.mk₀ (α.app X)).precomp (G.obj Y) (zero_add n)).comp
        (G.mapExtAddHom X Y n : Ext.{eC} X Y n →+
          Ext.{eD} (G.obj X) (G.obj Y) n)).range := by
  change (((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n)).comp
    (F.mapExtAddHom X Y n)).range = _
  congr 1
  ext a
  exact Ext.mapExactFunctor_comp_mk₀_natTransApp a α

/-- The additive cokernel in the mixed endpoint group of a coefficient transformation. -/
abbrev MixedCokernel (X Y : C) (n : ℕ) :=
  Ext.{eD} (F.obj X) (G.obj Y) n ⧸ mixedImage α X Y n

private theorem image_fromLeft (X Y : C) (n : ℕ) :
    image F X Y n ≤ (mixedImage α X Y n).comap
      ((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n)) := by
  rintro x ⟨a, rfl⟩
  exact ⟨a, rfl⟩

private theorem image_fromRight (X Y : C) (n : ℕ) :
    image G X Y n ≤ (mixedImage α X Y n).comap
      ((Ext.mk₀ (α.app X)).precomp (G.obj Y) (zero_add n)) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  exact Ext.mapExactFunctor_comp_mk₀_natTransApp a α

/-- Postcomposition with the coefficient transformation descends to the mixed cokernel. -/
def fromLeft (X Y : C) (n : ℕ) : Cokernel F X Y n →+ MixedCokernel α X Y n :=
  QuotientAddGroup.map (image F X Y n) (mixedImage α X Y n)
    ((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n)) (image_fromLeft α X Y n)

/-- Precomposition with the coefficient transformation descends to the same mixed cokernel. -/
def fromRight (X Y : C) (n : ℕ) : Cokernel G X Y n →+ MixedCokernel α X Y n :=
  QuotientAddGroup.map (image G X Y n) (mixedImage α X Y n)
    ((Ext.mk₀ (α.app X)).precomp (G.obj Y) (zero_add n)) (image_fromRight α X Y n)

@[simp]
theorem fromLeft_mk (X Y : C) (n : ℕ) (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    fromLeft α X Y n (a : Cokernel F X Y n) =
      (a.comp (Ext.mk₀ (α.app Y)) (add_zero n) : MixedCokernel α X Y n) := rfl

@[simp]
theorem fromRight_mk (X Y : C) (n : ℕ) (a : Ext.{eD} (G.obj X) (G.obj Y) n) :
    fromRight α X Y n (a : Cokernel G X Y n) =
      ((Ext.mk₀ (α.app X)).comp a (zero_add n) : MixedCokernel α X Y n) := rfl

private theorem post_change {X Y Z : C} {n d m : ℕ}
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (a.comp (γ.mapExactFunctor F) h).comp (Ext.mk₀ (α.app Z)) (add_zero m) =
      (a.comp (Ext.mk₀ (α.app Y)) (add_zero n)).comp (γ.mapExactFunctor G) h := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp γ α]

private theorem pre_change {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (a : Ext.{eD} (G.obj X) (G.obj Y) n) (h : d + n = m) :
    (Ext.mk₀ (α.app W)).comp ((φ.mapExactFunctor G).comp a h) (zero_add m) =
      (φ.mapExactFunctor F).comp ((Ext.mk₀ (α.app X)).comp a (zero_add n)) h := by
  calc
    _ = ((Ext.mk₀ (α.app W)).comp (φ.mapExactFunctor G) (zero_add d)).comp a h := by
      symm
      exact Ext.comp_assoc (Ext.mk₀ (α.app W)) (φ.mapExactFunctor G) a
        (zero_add d) h (by simpa only [zero_add] using h)
    _ = ((φ.mapExactFunctor F).comp (Ext.mk₀ (α.app X)) (add_zero d)).comp a h := by
      rw [Ext.mapExactFunctor_comp_mk₀_natTransApp φ α]
    _ = _ := Ext.comp_assoc_of_second_deg_zero _ _ _ h

private theorem mixedImage_postcomp {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    mixedImage α X Y n ≤ (mixedImage α X Z m).comap
      ((γ.mapExactFunctor G).postcomp (F.obj X) h) := by
  rintro x ⟨a, rfl⟩
  refine ⟨a.comp γ h, ?_⟩
  change ((a.comp γ h).mapExactFunctor F).comp (Ext.mk₀ (α.app Z)) (add_zero m) = _
  rw [Ext.mapExactFunctor_comp]
  exact post_change α (a.mapExactFunctor F) γ h

private theorem mixedImage_precomp {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    mixedImage α X Y n ≤ (mixedImage α W Y m).comap
      ((φ.mapExactFunctor F).precomp (G.obj Y) h) := by
  rintro x ⟨a, rfl⟩
  refine ⟨φ.comp a h, ?_⟩
  change ((φ.comp a h).mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero m) = _
  rw [Ext.mapExactFunctor_comp]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ h

/-- The right source action on the mixed cokernel uses the image under `G`. -/
def postFromSourceMixed {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    MixedCokernel α X Y n →+ MixedCokernel α X Z m :=
  QuotientAddGroup.map (mixedImage α X Y n) (mixedImage α X Z m)
    ((γ.mapExactFunctor G).postcomp (F.obj X) h) (mixedImage_postcomp α γ h)

/-- The left source action on the mixed cokernel uses the image under `F`. -/
def preFromSourceMixed {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    MixedCokernel α X Y n →+ MixedCokernel α W Y m :=
  QuotientAddGroup.map (mixedImage α X Y n) (mixedImage α W Y m)
    ((φ.mapExactFunctor F).precomp (G.obj Y) h) (mixedImage_precomp α φ h)

@[simp]
theorem postFromSourceMixed_mk {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m)
    (a : Ext.{eD} (F.obj X) (G.obj Y) n) :
    postFromSourceMixed α γ h (a : MixedCokernel α X Y n) =
      (a.comp (γ.mapExactFunctor G) h : MixedCokernel α X Z m) := rfl

@[simp]
theorem preFromSourceMixed_mk {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m)
    (a : Ext.{eD} (F.obj X) (G.obj Y) n) :
    preFromSourceMixed α φ h (a : MixedCokernel α X Y n) =
      ((φ.mapExactFunctor F).comp a h : MixedCokernel α W Y m) := rfl

/-- The left cospan map intertwines right source actions through coefficient naturality. -/
theorem fromLeft_postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (fromLeft α X Z m).comp (postFromSource F γ h) =
      (postFromSourceMixed α γ h).comp (fromLeft α X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((a.comp (γ.mapExactFunctor F) h).comp (Ext.mk₀ (α.app Z)) (add_zero m) :
    MixedCokernel α X Z m) = _
  exact congrArg (fun z => (z : MixedCokernel α X Z m)) (post_change α a γ h)

/-- The left cospan map commutes with the left source action. -/
theorem fromLeft_preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (fromLeft α W Y m).comp (preFromSource F φ h) =
      (preFromSourceMixed α φ h).comp (fromLeft α X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change (((φ.mapExactFunctor F).comp a h).comp (Ext.mk₀ (α.app Y)) (add_zero m) :
    MixedCokernel α W Y m) = _
  exact congrArg (fun z => (z : MixedCokernel α W Y m))
    (Ext.comp_assoc_of_third_deg_zero _ _ _ h)

/-- The right cospan map intertwines left source actions through coefficient naturality. -/
theorem fromRight_preFromSource {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (fromRight α W Y m).comp (preFromSource G φ h) =
      (preFromSourceMixed α φ h).comp (fromRight α X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((Ext.mk₀ (α.app W)).comp ((φ.mapExactFunctor G).comp a h) (zero_add m) :
    MixedCokernel α W Y m) = _
  exact congrArg (fun z => (z : MixedCokernel α W Y m)) (pre_change α φ a h)

/-- The right cospan map commutes with the right source action. -/
theorem fromRight_postFromSource {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (fromRight α X Z m).comp (postFromSource G γ h) =
      (postFromSourceMixed α γ h).comp (fromRight α X Y n) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  change ((Ext.mk₀ (α.app X)).comp (a.comp (γ.mapExactFunctor G) h) (zero_add m) :
    MixedCokernel α X Z m) = _
  exact congrArg (fun z => (z : MixedCokernel α X Z m))
    (Ext.comp_assoc (Ext.mk₀ (α.app X)) a (γ.mapExactFunctor G)
      (zero_add n) h (by simpa only [zero_add] using h)).symm

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
