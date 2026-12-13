/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefix
public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularProductNaturality

/-!
# Coefficient naturality of finite triangular prefixes

Family maps commuting with the prescribed diagonals and earlier-row entries
intertwine both maps of the actual finite-prefix isomorphisms. The family maps
may be noninvertible. Zero extension and native prefix projections carry the
existing countable-product naturality square to the specified finite products.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

section ProductMaps

variable (N : ℕ) (X X' : ℕ → C) [HasProduct X] [HasProduct X']
  [HasProduct (fun k : Fin N => X k.val)] [HasProduct (fun k : Fin N => X' k.val)]
  (x : ∀ n, X n ⟶ X' n)

/-- The zero extension has zero actual projection outside its finite prefix. -/
@[reassoc]
theorem finitePrefixSection_π_of_not_lt (n : ℕ) (hn : ¬n < N) :
    finitePrefixSection N X ≫ Pi.π X n = 0 := by
  simp only [finitePrefixSection, Pi.lift_comp_π, dif_neg hn]

/-- Zero extension commutes with arbitrary family coefficient maps. -/
theorem finitePrefixSection_naturality :
    Pi.map (fun k : Fin N => x k.val) ≫ finitePrefixSection N X' =
      finitePrefixSection N X ≫ Pi.map x := by
  apply Pi.hom_ext
  intro n
  by_cases hn : n < N
  · simp only [Category.assoc, Pi.map_π, finitePrefixSection_π N X' n hn,
      finitePrefixSection_π_assoc N X n hn]
  · simp only [Category.assoc, Pi.map_π, finitePrefixSection_π_of_not_lt N X' n hn,
      finitePrefixSection_π_of_not_lt_assoc N X n hn, comp_zero, zero_comp]

private theorem finitePrefixProjection_naturality :
    Pi.map x ≫ Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) =
      Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) ≫
        Pi.map (fun k : Fin N => x k.val) := by
  simp only [Pi.map_comp_map', Pi.map'_comp_map, Category.comp_id, Category.id_comp]

end ProductMaps

section Triangles

variable (X Y X' Y' : ℕ → C) [HasProduct X] [HasProduct Y]
  [HasProduct X'] [HasProduct Y']
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (d' : ∀ n, X' n ≅ Y' n) (a' : ∀ n, (k : Fin n) → X' k.val ⟶ Y' n)
  (x : ∀ n, X n ⟶ X' n) (y : ∀ n, Y n ⟶ Y' n)
  (hd : ∀ n, x n ≫ (d' n).hom = (d n).hom ≫ y n)
  (ha : ∀ n (k : Fin n), x k.val ≫ a' n k = a n k ≫ y n)
  (N : ℕ) [HasProduct (fun k : Fin N => X k.val)]
  [HasProduct (fun k : Fin N => Y k.val)]
  [HasProduct (fun k : Fin N => X' k.val)]
  [HasProduct (fun k : Fin N => Y' k.val)]

local notation "T" => lowerTriangularIso X Y d a
local notation "T'" => lowerTriangularIso X' Y' d' a'
local notation "FT" => lowerTriangularFinitePrefixIso X Y d a N
local notation "FT'" => lowerTriangularFinitePrefixIso X' Y' d' a' N
local notation "zx" => finitePrefixSection N X
local notation "zx'" => finitePrefixSection N X'
local notation "zy" => finitePrefixSection N Y
local notation "zy'" => finitePrefixSection N Y'
local notation "px" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ X ⟶ ∏ᶜ (fun k : Fin N => X k.val))
local notation "px'" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ X' ⟶ ∏ᶜ (fun k : Fin N => X' k.val))
local notation "py" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ Y ⟶ ∏ᶜ (fun k : Fin N => Y k.val))
local notation "py'" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ Y' ⟶ ∏ᶜ (fun k : Fin N => Y' k.val))

include hd ha

/-- The original diagonal/earlier-row coefficient square intertwines the actual
finite-prefix forward maps. -/
theorem lowerTriangularFinitePrefixIso_hom_naturality :
    Pi.map (fun k : Fin N => x k.val) ≫ FT'.hom =
      FT.hom ≫ Pi.map (fun k : Fin N => y k.val) := by
  have hx := finitePrefixSection_naturality N X X' x
  have ht : Pi.map x ≫ T'.hom = T.hom ≫ Pi.map y :=
    lowerTriangularMap_naturality X Y X' Y' d a d' a' x y hd ha
  have hy := finitePrefixProjection_naturality N Y Y' y
  change Pi.map (fun k : Fin N => x k.val) ≫ zx' ≫ T'.hom ≫ py' =
    (zx ≫ T.hom ≫ py) ≫ Pi.map (fun k : Fin N => y k.val)
  calc
    _ = (zx ≫ Pi.map x) ≫ T'.hom ≫ py' := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ T'.hom ≫ py') hx
    _ = zx ≫ T.hom ≫ Pi.map y ≫ py' := by
      simpa only [Category.assoc] using
        congrArg (fun f => zx ≫ f ≫ py') ht
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => zx ≫ T.hom ≫ f) hy

/-- The same original coefficient square intertwines the actual finite-prefix
inverse maps, using the existing countable inverse naturality. -/
theorem lowerTriangularFinitePrefixIso_inv_naturality :
    Pi.map (fun k : Fin N => y k.val) ≫ FT'.inv =
      FT.inv ≫ Pi.map (fun k : Fin N => x k.val) := by
  have hy := finitePrefixSection_naturality N Y Y' y
  have ht : Pi.map y ≫ T'.inv = T.inv ≫ Pi.map x :=
    lowerTriangularInverseMap_naturality X Y X' Y' d a d' a' x y hd ha
  have hx := finitePrefixProjection_naturality N X X' x
  change Pi.map (fun k : Fin N => y k.val) ≫ zy' ≫ T'.inv ≫ px' =
    (zy ≫ T.inv ≫ px) ≫ Pi.map (fun k : Fin N => x k.val)
  calc
    _ = (zy ≫ Pi.map y) ≫ T'.inv ≫ px' := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ T'.inv ≫ px') hy
    _ = zy ≫ T.inv ≫ Pi.map x ≫ px' := by
      simpa only [Category.assoc] using
        congrArg (fun f => zy ≫ f ≫ px') ht
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => zy ≫ T.inv ≫ f) hx

end Triangles

end CategoryTheory.Limits.Pi
