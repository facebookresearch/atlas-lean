/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitiveEquation

/-!
# Universal skew-primitive kernels

Native kernels represent morphisms satisfying the two-point skew-primitive
equation. Their universal maps are functorial for comonoid morphisms preserving
the chosen points. The actual difference of group-like points gives a canonical
map from the tensor unit into this kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.SkewPrimitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasKernels C] {A B D : C} [ComonObj A] [ComonObj B] [ComonObj D]

/-- The skew-primitive object is the native kernel of the skew equation. -/
abbrev object (g h : 𝟙_ C ⟶ A) : C := kernel (equation g h)

/-- Its canonical inclusion into the original comonoid. -/
def ι (g h : 𝟙_ C ⟶ A) : object g h ⟶ A := kernel.ι (equation g h)

/-- The inclusion satisfies the original two-point coproduct formula. -/
@[reassoc]
theorem ι_comul (g h : 𝟙_ C ⟶ A) :
    ι g h ≫ Δ[A] = ι g h ≫ rightInsertion h + ι g h ≫ leftInsertion g :=
  (condition_iff g h (ι g h)).mp (kernel.condition (equation g h))

/-- Inclusion detects equality of maps into the skew-primitive kernel. -/
theorem hom_ext (g h : 𝟙_ C ⟶ A) {X : C} {a b : X ⟶ object g h}
    (hab : a ≫ ι g h = b ≫ ι g h) : a = b :=
  (cancel_mono (kernel.ι (equation g h))).mp hab

/-- Universal descent of a morphism with the actual skew coproduct formula. -/
def lift (g h : 𝟙_ C ⟶ A) {X : C} (a : X ⟶ A)
    (ha : a ≫ Δ[A] = a ≫ rightInsertion h + a ≫ leftInsertion g) :
    X ⟶ object g h := kernel.lift _ a ((condition_iff g h a).mpr ha)

/-- The descended map retains the original morphism after inclusion. -/
@[reassoc (attr := simp)]
theorem lift_ι (g h : 𝟙_ C ⟶ A) {X : C} (a : X ⟶ A)
    (ha : a ≫ Δ[A] = a ≫ rightInsertion h + a ≫ leftInsertion g) :
    lift g h a ha ≫ ι g h = a := kernel.lift_ι _ _ _

/-- The descent is the unique map with this inclusion. -/
theorem lift_unique (g h : 𝟙_ C ⟶ A) {X : C} (a : X ⟶ A)
    (ha : a ≫ Δ[A] = a ≫ rightInsertion h + a ≫ leftInsertion g)
    (b : X ⟶ object g h) (hb : b ≫ ι g h = a) : b = lift g h a ha := by
  apply hom_ext g h
  rw [hb, lift_ι]

/-- A point-preserving comonoid map induces a native map of skew kernels. -/
def map (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    object g h ⟶ object g' h' :=
  kernel.map (equation g h) (equation g' h') f (f ⊗ₘ f)
    (equation_naturality g h g' h' f hg hh)

/-- The skew map retains the actual original comonoid morphism. -/
@[reassoc (attr := simp)]
theorem map_ι (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    map g h g' h' f hg hh ≫ ι g' h' = ι g h ≫ f := kernel.lift_ι _ _ _

/-- The identity comonoid map induces the identity skew map. -/
@[simp]
theorem map_id (g h : 𝟙_ C ⟶ A) : map g h g h (𝟙 A) (by simp) (by simp) =
    𝟙 (object g h) := by
  apply hom_ext g h
  simp

/-- Successive point-preserving maps compose without changing the source equation. -/
theorem map_comp (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B) (g'' h'' : 𝟙_ C ⟶ D)
    (f : A ⟶ B) (k : B ⟶ D) [IsComonHom f] [IsComonHom k]
    (hg : g ≫ f = g') (hh : h ≫ f = h')
    (kg : g' ≫ k = g'') (kh : h' ≫ k = h'') :
    map g h g' h' f hg hh ≫ map g' h' g'' h'' k kg kh =
      map g h g'' h'' (f ≫ k) (by rw [← Category.assoc, hg, kg])
        (by rw [← Category.assoc, hh, kh]) := by
  apply hom_ext g'' h''
  simp only [Category.assoc, map_ι]
  simp only [← Category.assoc, map_ι]
  simp only [Category.assoc]

/-- A comonoid isomorphism preserving the points gives an isomorphism of skew kernels. -/
def iso (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    (e : A ≅ B) [IsComonHom e.hom] (hg : g ≫ e.hom = g') (hh : h ≫ e.hom = h') :
    object g h ≅ object g' h' where
  hom := map g h g' h' e.hom hg hh
  inv := map g' h' g h e.inv
    (by rw [← hg, Category.assoc, e.hom_inv_id, Category.comp_id])
    (by rw [← hh, Category.assoc, e.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply hom_ext g h
    simp only [Category.assoc, map_ι]
    simp only [← Category.assoc, map_ι]
    simp
  inv_hom_id := by
    apply hom_ext g' h'
    simp only [Category.assoc, map_ι]
    simp only [← Category.assoc, map_ι]
    simp

attribute [local instance] ComonObj.instTensorUnit

/-- The point difference descends to the skew-primitive kernel. -/
def difference (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    𝟙_ C ⟶ object g h := kernel.lift _ (g - h) (difference_condition g h)

/-- Its inclusion is the original point difference. -/
@[reassoc (attr := simp)]
theorem difference_ι (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    difference g h ≫ ι g h = g - h := kernel.lift_ι _ _ _

/-- The point difference is natural for maps preserving both points. -/
@[reassoc]
theorem difference_map (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    difference g h ≫ map g h g' h' f hg hh = difference g' h' := by
  apply hom_ext g' h'
  rw [Category.assoc, map_ι, ← Category.assoc, difference_ι,
    Preadditive.sub_comp, hg, hh, difference_ι]

end CategoryTheory.ComonObj.SkewPrimitives
