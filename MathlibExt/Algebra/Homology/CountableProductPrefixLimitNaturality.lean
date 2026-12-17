/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixLimit
public import MathlibExt.Algebra.Homology.CountableProductPrefixDepthNaturality

/-!
# Coefficient naturality of the original prefix inverse-limit cone

The actual depth-family square gives a natural map of the prefix towers.
Native limMap uses only their specified, already proved limits. The original
product-complex charts identify that map with the original cochain family map.
Identity and composition therefore hold on the same limiting complexes.

An original product tuple enters before the inverse-limit comparison and is
read at an actual finite-prefix coordinate. No functor preserves this limit
as a hypothesis, and no expected limit comparison is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uJ vJ

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {J : Type uJ} [Category.{vJ} J]
  (K : J ⥤ HomologicalComplex C c) (X : J ⥤ (I → ℕ → C))
  [∀ j i, HasProduct (X.obj j i)]
  (χ : ∀ j i, (K.obj j).X i ≅ ∏ᶜ X.obj j i)
  (b : ∀ j i l n, X.obj j i n ⟶ X.obj j l n)
  (a : ∀ j i l n, (k : Fin n) → X.obj j i k.val ⟶ X.obj j l n)
  (hrow : ∀ j i l n, (K.obj j).d i l ≫ (χ j l).hom ≫ Pi.π (X.obj j l) n =
    (χ j i).hom ≫ (Pi.π (X.obj j i) n ≫ b j i l n +
      ∑ k : Fin n, Pi.π (X.obj j i) k.val ≫ a j i l n k))
  (hcoeff : ∀ {j k} (f : j ⟶ k) i n,
    (K.map f).f i ≫ (χ k i).hom ≫ Pi.π (X.obj k i) n =
      (χ j i).hom ≫ Pi.π (X.obj j i) n ≫ X.map f i n)

local instance limitPrefixProducts (N : ℕ) :
    ∀ j i, HasProduct (fun n : Fin N => X.obj j i n.val) :=
  fun _ _ => by infer_instance

local notation "F" j => countableProductPrefixFunctor
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j)
local notation "p" N j => countableProductPrefixProjection
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) N
local notation "PF" N => countableProductPrefixCoefficientFunctor K X χ b a hrow hcoeff N
local notation "πP" N => countableProductPrefixCoefficientProjection K X χ b a hrow hcoeff N
local notation "L" j => countableProductPrefixLimitIso
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j)

local instance coefficientPrefixTower_hasLimit (j : J) : HasLimit (F j) :=
  countableProductPrefixFunctor_hasLimit
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j)

/-- The same original family map acts on every actual depth of its prefix tower. -/
def countableProductPrefixCoefficientTowerMap {j k : J} (f : j ⟶ k) : F j ⟶ F k where
  app z := (PF (z : ℤ).toNat).map f
  naturality z w g := by
    simpa only [countableProductPrefixFunctor] using
      (countableProductPrefix_depth_family K X χ b a hrow hcoeff
        (w : ℤ).toNat (z : ℤ).toNat
        (by have h : (w : ℤ) ≤ (z : ℤ) := leOfHom g; omega) f).symm

local notation "α" f => countableProductPrefixCoefficientTowerMap K X χ b a hrow hcoeff f

/-- The original cochain family map is the actual morphism between the two limit cones. -/
def countableProductPrefixCoefficientConeMap {j k : J} (f : j ⟶ k) :
    (Cone.postcompose (α f)).obj
        (countableProductPrefixCone (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j)) ⟶
      countableProductPrefixCone (K.obj k) (X.obj k) (χ k) (b k) (a k) (hrow k) where
  hom := K.map f
  w z := (πP (z : ℤ).toNat).naturality f

/-- Native universal limit maps give an actual morphism of the limiting complexes. -/
def countableProductPrefixCoefficientLimitMap {j k : J} (f : j ⟶ k) :
    limit (F j) ⟶ limit (F k) :=
  limMap (α f)

local notation "λ" f => countableProductPrefixCoefficientLimitMap K X χ b a hrow hcoeff f

/-- Every actual finite-limit projection retains the same original family coefficient map. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixCoefficientLimitMap_π {j k : J} (f : j ⟶ k)
    (z : OrderDual ℤ) :
    λ f ≫ limit.π (F k) z =
      limit.π (F j) z ≫ (PF (z : ℤ).toNat).map f :=
  limMap_π (α f) z

/-- The earned original limit charts recover exactly the original cochain family map. -/
@[reassoc]
theorem countableProductPrefixCoefficientLimitMap_chart {j k : J} (f : j ⟶ k) :
    λ f ≫ (L k).hom = (L j).hom ≫ K.map f := by
  apply countableProductPrefixProjection_jointly_monic
    (K.obj k) (X.obj k) (χ k) (b k) (a k) (hrow k)
  intro z
  calc
    _ = λ f ≫ limit.π (F k) z := by
      rw [Category.assoc, countableProductPrefixLimitIso_hom_projection]
    _ = limit.π (F j) z ≫ (PF (z : ℤ).toNat).map f :=
      countableProductPrefixCoefficientLimitMap_π K X χ b a hrow hcoeff f z
    _ = ((L j).hom ≫ p (z : ℤ).toNat j) ≫ (PF (z : ℤ).toNat).map f := by
      rw [countableProductPrefixLimitIso_hom_projection]
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun g => (L j).hom ≫ g) ((πP (z : ℤ).toNat).naturality f).symm

/-- The original complex, inserted before the chosen limit, sees the same original map. -/
theorem countableProductPrefixCoefficientLimitMap_original {j k : J} (f : j ⟶ k) :
    (L j).inv ≫ λ f ≫ (L k).hom = K.map f := by
  rw [countableProductPrefixCoefficientLimitMap_chart, Iso.inv_hom_id_assoc]

/-- Original source maps to the chosen limit retain every original target prefix. -/
@[reassoc]
theorem countableProductPrefixCoefficientLimitMap_original_projection
    {j k : J} (f : j ⟶ k) (z : OrderDual ℤ) :
    (L j).inv ≫ λ f ≫ limit.π (F k) z = K.map f ≫ p (z : ℤ).toNat k := by
  calc
    _ = (L j).inv ≫ limit.π (F j) z ≫ (PF (z : ℤ).toNat).map f := by
      rw [countableProductPrefixCoefficientLimitMap_π]
    _ = p (z : ℤ).toNat j ≫ (PF (z : ℤ).toNat).map f := by
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫ (PF (z : ℤ).toNat).map f)
          (countableProductPrefixLimitIso_inv_projection
            (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) z)
    _ = _ := ((πP (z : ℤ).toNat).naturality f).symm

/-- The universal limit map of an identity coefficient is the actual identity complex map. -/
@[simp]
theorem countableProductPrefixCoefficientLimitMap_id (j : J) :
    λ (𝟙 j) = 𝟙 (limit (F j)) := by
  apply (cancel_mono (L j).hom).mp
  rw [countableProductPrefixCoefficientLimitMap_chart, K.map_id,
    Category.comp_id, Category.id_comp]

/-- Native limit maps compose through the original family maps and earned limit charts. -/
theorem countableProductPrefixCoefficientLimitMap_comp {j k l : J}
    (f : j ⟶ k) (g : k ⟶ l) :
    λ (f ≫ g) = λ f ≫ λ g := by
  apply (cancel_mono (L l).hom).mp
  calc
    _ = (L j).hom ≫ K.map f ≫ K.map g := by
      rw [countableProductPrefixCoefficientLimitMap_chart, K.map_comp]
    _ = (λ f ≫ (L k).hom) ≫ K.map g := by
      simpa only [Category.assoc] using
        congrArg (fun h => h ≫ K.map g)
          (countableProductPrefixCoefficientLimitMap_chart K X χ b a hrow hcoeff f).symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun h => λ f ≫ h)
          (countableProductPrefixCoefficientLimitMap_chart K X χ b a hrow hcoeff g).symm

/-- The specified limits of the original prefix towers form the actual coefficient functor. -/
def countableProductPrefixCoefficientLimitFunctor : J ⥤ HomologicalComplex C c where
  obj j := limit (F j)
  map f := λ f
  map_id := countableProductPrefixCoefficientLimitMap_id K X χ b a hrow hcoeff
  map_comp f g := countableProductPrefixCoefficientLimitMap_comp K X χ b a hrow hcoeff f g

/-- The original complexes are naturally isomorphic to their specified prefix limits. -/
def countableProductPrefixCoefficientLimitNatIso :
    countableProductPrefixCoefficientLimitFunctor K X χ b a hrow hcoeff ≅ K :=
  NatIso.ofComponents (fun j => L j) (by
    intro j k f
    exact countableProductPrefixCoefficientLimitMap_chart K X χ b a hrow hcoeff f)

/-- An original product tuple enters before the inverse-limit chart and retains
its actual coefficient at every finite prefix coordinate. -/
theorem countableProductPrefixCoefficientLimitMap_tuple {j k : J} (f : j ⟶ k)
    (i : I) (z : OrderDual ℤ) (n : Fin (z : ℤ).toNat) {Z : C}
    (u : Z ⟶ ∏ᶜ X.obj j i) :
    u ≫ (χ j i).inv ≫ (L j).inv.f i ≫ (λ f).f i ≫ (limit.π (F k) z).f i ≫
        Pi.π (fun l : Fin (z : ℤ).toNat => X.obj k i l.val) n =
      u ≫ Pi.π (X.obj j i) n.val ≫ X.map f i n.val := by
  have h := congrArg
    (fun g : K.obj j ⟶ (PF (z : ℤ).toNat).obj k =>
      g.f i ≫ Pi.π (fun l : Fin (z : ℤ).toNat => X.obj k i l.val) n)
    (countableProductPrefixCoefficientLimitMap_original_projection
      K X χ b a hrow hcoeff f z)
  calc
    _ = u ≫ (χ j i).inv ≫ (K.map f).f i ≫ (χ k i).hom ≫
        Pi.π (X.obj k i) n.val := by
      have hp := congrArg (fun g => u ≫ (χ j i).inv ≫ g) h
      simpa only [comp_f, countableProductPrefixProjection_f, Pi.finitePrefixProjection,
        Category.assoc, Pi.map'_comp_π, Category.comp_id] using hp
    _ = _ := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun g => u ≫ (χ j i).inv ≫ g) (hcoeff f i n.val)

end HomologicalComplex

