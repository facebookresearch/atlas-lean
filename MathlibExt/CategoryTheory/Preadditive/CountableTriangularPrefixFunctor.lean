/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefixNaturality

/-!
# Functor transport of the actual finite triangular prefixes

An additive functor preserving the two countable products and the two specified
finite products transports restriction, zero extension and the same finite-prefix
isomorphism. Equal original prefixes remain equal after either transported map.
The products of the mapped families are earned from the native limiting fans.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

section ProductMaps

variable (N : ℕ) (X : ℕ → C) [HasProduct X]
  [HasProduct (fun k : Fin N => X k.val)]
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => X k.val)) H]

local notation "HX" => fun n : ℕ => H.obj (X n)
local notation "FX" => fun k : Fin N => X k.val
local notation "HFX" => fun k : Fin N => H.obj (X k.val)

local instance : HasProduct HX := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun n => H.map (Pi.π X n)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct HFX := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ FX)) (fun k => H.map (Pi.π FX k)),
    isLimitOfHasProductOfPreservesLimit H FX⟩

/-- The original finite restriction commutes with exactly its two native product charts. -/
theorem finitePrefixRestriction_map_product :
    (PreservesProduct.iso H X).hom ≫
        (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
          ∏ᶜ HX ⟶ ∏ᶜ HFX) =
      H.map (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
        ∏ᶜ X ⟶ ∏ᶜ FX) ≫ (PreservesProduct.iso H FX).hom := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.map'_comp_π, Category.comp_id,
    PreservesProduct.iso_hom, piComparison_comp_π, ← H.map_comp,
    Pi.map'_comp_π, Category.comp_id]

/-- The same zero extension is transported, including every row outside the prefix. -/
theorem finitePrefixSection_map_product :
    H.map (finitePrefixSection N X) ≫ (PreservesProduct.iso H X).hom =
      (PreservesProduct.iso H FX).hom ≫ finitePrefixSection N HX := by
  apply Pi.hom_ext
  intro n
  by_cases hn : n < N
  · simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      ← H.map_comp, finitePrefixSection_π N X n hn,
      finitePrefixSection_π N HX n hn]
  · simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π,
      ← H.map_comp, finitePrefixSection_π_of_not_lt N X n hn,
      finitePrefixSection_π_of_not_lt N HX n hn, H.map_zero, comp_zero]

end ProductMaps

section FiniteTriangles

variable (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (N : ℕ) [HasProduct (fun k : Fin N => X k.val)]
  [HasProduct (fun k : Fin N => Y k.val)]
  (H : C ⥤ D) [H.Additive]
  [PreservesLimit (Discrete.functor X) H] [PreservesLimit (Discrete.functor Y) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => X k.val)) H]
  [PreservesLimit (Discrete.functor (fun k : Fin N => Y k.val)) H]

local notation "HX" => fun n : ℕ => H.obj (X n)
local notation "HY" => fun n : ℕ => H.obj (Y n)
local notation "FX" => fun k : Fin N => X k.val
local notation "FY" => fun k : Fin N => Y k.val
local notation "Hd" => fun n => H.mapIso (d n)
local notation "Ha" => fun n k => H.map (a n k)

local instance : HasProduct HX := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ X)) (fun n => H.map (Pi.π X n)),
    isLimitOfHasProductOfPreservesLimit H X⟩
local instance : HasProduct HY := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ Y)) (fun n => H.map (Pi.π Y n)),
    isLimitOfHasProductOfPreservesLimit H Y⟩
local instance : HasProduct (fun k : Fin N => HX k.val) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ FX)) (fun k => H.map (Pi.π FX k)),
    isLimitOfHasProductOfPreservesLimit H FX⟩
local instance : HasProduct (fun k : Fin N => HY k.val) := HasLimit.mk
  ⟨Fan.mk (H.obj (∏ᶜ FY)) (fun k => H.map (Pi.π FY k)),
    isLimitOfHasProductOfPreservesLimit H FY⟩

local notation "T" => lowerTriangularIso X Y d a
local notation "TH" => lowerTriangularIso HX HY Hd Ha
local notation "FT" => lowerTriangularFinitePrefixIso X Y d a N
local notation "FTH" => lowerTriangularFinitePrefixIso HX HY Hd Ha N
local notation "px" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ X ⟶ ∏ᶜ FX)
local notation "py" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ Y ⟶ ∏ᶜ FY)
local notation "pxH" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ HX ⟶ ∏ᶜ (fun k : Fin N => HX k.val))
local notation "pyH" => (Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _) :
  ∏ᶜ HY ⟶ ∏ᶜ (fun k : Fin N => HY k.val))

/-- The actual finite-prefix isomorphism transports through the specified finite products. -/
theorem lowerTriangularFinitePrefixIso_map_product :
    H.mapIso FT ≪≫ PreservesProduct.iso H FY =
      PreservesProduct.iso H FX ≪≫ FTH := by
  apply Iso.ext
  change H.map (finitePrefixSection N X ≫ T.hom ≫ py) ≫
      (PreservesProduct.iso H FY).hom =
    (PreservesProduct.iso H FX).hom ≫ (finitePrefixSection N HX ≫ TH.hom ≫ pyH)
  calc
    _ = H.map (finitePrefixSection N X) ≫ H.map T.hom ≫
        (H.map py ≫ (PreservesProduct.iso H FY).hom) := by
          simp only [H.map_comp, Category.assoc]
    _ = H.map (finitePrefixSection N X) ≫ H.map T.hom ≫
        ((PreservesProduct.iso H Y).hom ≫ pyH) :=
      congrArg (fun f => H.map (finitePrefixSection N X) ≫ H.map T.hom ≫ f)
        (finitePrefixRestriction_map_product N Y H).symm
    _ = (H.map (finitePrefixSection N X) ≫ (PreservesProduct.iso H X).hom) ≫
        TH.hom ≫ pyH := by
          simpa only [Category.assoc] using
            congrArg (fun f => H.map (finitePrefixSection N X) ≫ f ≫ pyH)
              (lowerTriangularMap_map_product X Y d a H)
    _ = ((PreservesProduct.iso H FX).hom ≫ finitePrefixSection N HX) ≫
        TH.hom ≫ pyH :=
      congrArg (fun f => f ≫ TH.hom ≫ pyH) (finitePrefixSection_map_product N X H)
    _ = _ := by simp only [Category.assoc]

/-- Both paths use the existing finite inverse, obtained by taking the actual Iso inverses. -/
theorem lowerTriangularFinitePrefixIso_inv_map_product :
    (PreservesProduct.iso H FY).inv ≫ H.map FT.inv =
      FTH.inv ≫ (PreservesProduct.iso H FX).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun e => e.inv) (lowerTriangularFinitePrefixIso_map_product X Y d a N H)

/-- Equal original input prefixes remain equal after the transported forward map. -/
theorem lowerTriangularIso_hom_finitePrefix_map_product {Z : C} (f g : Z ⟶ ∏ᶜ X)
    (h : f ≫ px = g ≫ px) :
    ((H.map f ≫ (PreservesProduct.iso H X).hom) ≫ TH.hom) ≫ pyH =
      ((H.map g ≫ (PreservesProduct.iso H X).hom) ≫ TH.hom) ≫ pyH := by
  have hh : (H.map f ≫ (PreservesProduct.iso H X).hom) ≫ pxH =
      (H.map g ≫ (PreservesProduct.iso H X).hom) ≫ pxH := by
    simpa only [H.map_comp, Category.assoc,
      ← finitePrefixRestriction_map_product N X H] using
        congrArg (fun k => H.map k ≫ (PreservesProduct.iso H FX).hom) h
  exact lowerTriangularIso_hom_finitePrefix HX HY Hd Ha N _ _ hh

/-- Equal original target prefixes remain equal after the transported actual inverse. -/
theorem lowerTriangularIso_inv_finitePrefix_map_product {Z : C} (f g : Z ⟶ ∏ᶜ Y)
    (h : f ≫ py = g ≫ py) :
    ((H.map f ≫ (PreservesProduct.iso H Y).hom) ≫ TH.inv) ≫ pxH =
      ((H.map g ≫ (PreservesProduct.iso H Y).hom) ≫ TH.inv) ≫ pxH := by
  have hh : (H.map f ≫ (PreservesProduct.iso H Y).hom) ≫ pyH =
      (H.map g ≫ (PreservesProduct.iso H Y).hom) ≫ pyH := by
    simpa only [H.map_comp, Category.assoc,
      ← finitePrefixRestriction_map_product N Y H] using
        congrArg (fun k => H.map k ≫ (PreservesProduct.iso H FY).hom) h
  exact lowerTriangularIso_inv_finitePrefix HX HY Hd Ha N _ _ hh

end FiniteTriangles

end CategoryTheory.Limits.Pi

