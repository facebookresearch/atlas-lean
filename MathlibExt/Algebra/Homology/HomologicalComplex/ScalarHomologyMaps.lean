/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionHomology
public import Mathlib.Algebra.Module.End

/-!
# Scalar transport of actual homology maps

The earned S-linear homology comparison transports any original
homology map, not only maps with a chosen chain representative.
Identity, composition, addition and scalar multiplication are retained.
When a chain representative is present, the transported map is its
actual native scalar-extension homology map.

The endomorphism specialization is a ring homomorphism. It need not
be injective for a nonflat scalar homomorphism; no faithfulness or
scalar-flatness condition is imposed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u v w

namespace ModuleCat.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R

/-- The actual native extension map is semilinear in the original scalar on morphisms. -/
theorem extension_map_smul (f : R →+* S) {X Y : MR} (r : R) (g : X ⟶ Y) :
    (ModuleCat.extendScalars f).map (r • g) = f r • (ModuleCat.extendScalars f).map g := by
  letI : Algebra R S := f.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1 : S) ⊗ₜ[R,f] (r • g x) = f r • ((1 : S) ⊗ₜ[R,f] g x)
  rw [← TensorProduct.smul_tmul', ModuleCat.ExtendScalars.smul_tmul]
  simp only [RingHom.toModule_smul, smul_eq_mul, mul_one]

end ModuleCat.ScalarBaseChange

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "MS" => ModuleCat.{max u v w} S
local notation "ChR" => ChainComplex MR ℕ

variable (f : R →+* S) (K L : ChR)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
  (hLX : ∀ n : ℕ, Module.Flat R (L.X n))
  (hLH : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- Actual S-linear transport of an arbitrary original native homology map. -/
def scalarHomologyMap (n : ℕ) (g : K.homology n ⟶ L.homology n) :
    ((extension f).obj K).homology n ⟶ ((extension f).obj L).homology n :=
  (scalarExtensionHomologyIso f K hX hH n).hom ≫
    (ModuleCat.extendScalars f).map g ≫ (scalarExtensionHomologyIso f L hLX hLH n).inv

/-- The transported map satisfies its defining canonical comparison square. -/
@[reassoc]
theorem scalarHomologyMap_comp_comparison (n : ℕ) (g : K.homology n ⟶ L.homology n) :
    scalarHomologyMap f K L hX hH hLX hLH n g ≫
        (scalarExtensionHomologyIso f L hLX hLH n).hom =
      (scalarExtensionHomologyIso f K hX hH n).hom ≫ (ModuleCat.extendScalars f).map g := by
  simp only [scalarHomologyMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse comparison identifies the same transported map. -/
@[reassoc]
theorem comparison_inv_comp_scalarHomologyMap (n : ℕ)
    (g : K.homology n ⟶ L.homology n) :
    (scalarExtensionHomologyIso f K hX hH n).inv ≫
        scalarHomologyMap f K L hX hH hLX hLH n g =
      (ModuleCat.extendScalars f).map g ≫ (scalarExtensionHomologyIso f L hLX hLH n).inv := by
  simp only [scalarHomologyMap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Scalar transport preserves the original zero map. -/
@[simp] theorem scalarHomologyMap_zero (n : ℕ) :
    scalarHomologyMap f K L hX hH hLX hLH n 0 = 0 := by
  simp only [scalarHomologyMap, Functor.map_zero, zero_comp, comp_zero]

/-- Scalar transport preserves the original sum of homology maps. -/
theorem scalarHomologyMap_add (n : ℕ) (g h : K.homology n ⟶ L.homology n) :
    scalarHomologyMap f K L hX hH hLX hLH n (g + h) =
      scalarHomologyMap f K L hX hH hLX hLH n g +
        scalarHomologyMap f K L hX hH hLX hLH n h := by
  simp only [scalarHomologyMap, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- Scalar transport preserves the original difference of homology maps. -/
theorem scalarHomologyMap_sub (n : ℕ) (g h : K.homology n ⟶ L.homology n) :
    scalarHomologyMap f K L hX hH hLX hLH n (g - h) =
      scalarHomologyMap f K L hX hH hLX hLH n g -
        scalarHomologyMap f K L hX hH hLX hLH n h := by
  simp only [scalarHomologyMap, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Original scalar multiplication becomes actual target scalar multiplication. -/
theorem scalarHomologyMap_smul (n : ℕ) (r : R) (g : K.homology n ⟶ L.homology n) :
    scalarHomologyMap f K L hX hH hLX hLH n (r • g) =
      f r • scalarHomologyMap f K L hX hH hLX hLH n g := by
  simp only [scalarHomologyMap, ModuleCat.ScalarBaseChange.extension_map_smul,
    Linear.comp_smul, Linear.smul_comp]

/-- An actual chain representative gives its actual native extended homology map. -/
theorem scalarHomologyMap_homologyMap (g : K ⟶ L) (n : ℕ) :
    scalarHomologyMap f K L hX hH hLX hLH n (homologyMap g n) =
      homologyMap ((extension f).map g) n := by
  apply (cancel_mono (scalarExtensionHomologyIso f L hLX hLH n).hom).mp
  rw [scalarHomologyMap_comp_comparison]
  exact (scalarExtensionHomologyIso_naturality f hX hH hLX hLH g n).symm

/-- Isomorphisms of original homology remain isomorphisms of actual extended homology. -/
theorem scalarHomologyMap_isIso (n : ℕ) (g : K.homology n ⟶ L.homology n) [IsIso g] :
    IsIso (scalarHomologyMap f K L hX hH hLX hLH n g) := by
  unfold scalarHomologyMap
  infer_instance

variable {K L}

/-- The original identity acts as the actual identity after scalar transport. -/
@[simp] theorem scalarHomologyMap_id (n : ℕ) :
    scalarHomologyMap f K K hX hH hX hH n (𝟙 _) = 𝟙 _ := by
  simp only [scalarHomologyMap, Functor.map_id, Category.id_comp, Iso.hom_inv_id]

variable {P : ChR}
  (hPX : ∀ n : ℕ, Module.Flat R (P.X n))
  (hPH : ∀ n : ℕ, Module.Flat R (P.homology n))

/-- Composition of arbitrary homology maps is retained, through the actual intermediate comparison. -/
theorem scalarHomologyMap_comp (n : ℕ)
    (g : K.homology n ⟶ L.homology n) (h : L.homology n ⟶ P.homology n) :
    scalarHomologyMap f K P hX hH hPX hPH n (g ≫ h) =
      scalarHomologyMap f K L hX hH hLX hLH n g ≫
        scalarHomologyMap f L P hLX hLH hPX hPH n h := by
  simp only [scalarHomologyMap, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

end HomologicalComplex.ScalarBaseChange
