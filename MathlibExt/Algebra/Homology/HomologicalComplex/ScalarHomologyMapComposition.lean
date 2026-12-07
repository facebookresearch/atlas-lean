/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionComposition
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyEndomorphism

/-!
# Two-step scalar transport of actual homology arrows

An arbitrary original native homology arrow can be transported
directly or successively along a scalar tower. The actual balanced
complex comparison identifies the resulting T-linear arrows.
This statement does not require a chosen chain representative.

If a chain representative is present, both arrows remain the actual
native scalar-extension homology maps. The endomorphism specialization
compares the two actual scalar-extension ring homomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "MT" => ModuleCat.{max u v w x} T
local notation "ChR" => ChainComplex MR ℕ
local notation "E" => ModuleCat.extendScalars

variable (f : R →+* S) (g : S →+* T) (K : ChR)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- The actual successive comparison, with the intermediate native flatness earned. -/
def successiveHomologyComparisonIso (n : ℕ) :
    ((extension g).obj ((extension f).obj K)).homology n ≅
      (E g).obj ((E f).obj (K.homology n)) :=
  scalarExtensionHomologyIso g ((extension f).obj K)
      (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n ≪≫
    (E g).mapIso (scalarExtensionHomologyIso f K hX hH n)

/-- The actual direct complex comparison and successive homology comparison agree. -/
@[reassoc]
theorem successiveHomologyComparisonIso_comp (n : ℕ) :
    homologyMap (extensionCompComplexIso f g K).hom n ≫
        (successiveHomologyComparisonIso f g K hX hH n).hom =
      (scalarExtensionHomologyIso (g.comp f) K hX hH n).hom ≫
        (ModuleCat.ScalarBaseChange.extensionCompIso f g).hom.app (K.homology n) :=
  scalarExtensionHomologyIso_comp f g K hX hH n

variable (L : ChR)
  (hLX : ∀ n : ℕ, Module.Flat R (L.X n))
  (hLH : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- The actual successive T-linear transport of an original homology arrow. -/
def successiveHomologyMap (n : ℕ) (h : K.homology n ⟶ L.homology n) :
    ((extension g).obj ((extension f).obj K)).homology n ⟶
      ((extension g).obj ((extension f).obj L)).homology n :=
  (successiveHomologyComparisonIso f g K hX hH n).hom ≫
    (E g).map ((E f).map h) ≫ (successiveHomologyComparisonIso f g L hLX hLH n).inv

/-- Successive transport equals the two actual applications of scalar homology transport. -/
theorem successiveHomologyMap_eq_scalarHomologyMap (n : ℕ)
    (h : K.homology n ⟶ L.homology n) :
    successiveHomologyMap f g K hX hH L hLX hLH n h =
      scalarHomologyMap g ((extension f).obj K) ((extension f).obj L)
        (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH)
        (intermediate_terms_flat f L hLX) (intermediate_homology_flat f L hLX hLH) n
        (scalarHomologyMap f K L hX hH hLX hLH n h) := by
  simp only [successiveHomologyMap, successiveHomologyComparisonIso,
    scalarHomologyMap, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]

/-- The direct and successive actual T-linear arrows agree through balanced scalar cancellation. -/
@[reassoc]
theorem scalarHomologyMap_tower (n : ℕ) (h : K.homology n ⟶ L.homology n) :
    scalarHomologyMap (g.comp f) K L hX hH hLX hLH n h ≫
        homologyMap (extensionCompComplexIso f g L).hom n =
      homologyMap (extensionCompComplexIso f g K).hom n ≫
        successiveHomologyMap f g K hX hH L hLX hLH n h := by
  apply (cancel_mono (successiveHomologyComparisonIso f g L hLX hLH n).hom).mp
  rw [Category.assoc, successiveHomologyComparisonIso_comp]
  simp only [successiveHomologyMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, successiveHomologyComparisonIso_comp]
  rw [← Category.assoc, scalarHomologyMap_comp_comparison]
  rw [Category.assoc, ModuleCat.ScalarBaseChange.extensionCompIso_hom_naturality]

/-- The actual chain representative has the same two-step scalar transport. -/
theorem successiveHomologyMap_homologyMap (h : K ⟶ L) (n : ℕ) :
    successiveHomologyMap f g K hX hH L hLX hLH n (homologyMap h n) =
      homologyMap ((extension g).map ((extension f).map h)) n := by
  rw [successiveHomologyMap_eq_scalarHomologyMap, scalarHomologyMap_homologyMap,
    scalarHomologyMap_homologyMap]

/-- Two actual endomorphism ring homomorphisms agree with direct extension after scalar cancellation. -/
theorem scalarEndomorphismRingHom_tower (n : ℕ) (h : Module.End R (K.homology n)) :
    ModuleCat.ofHom (scalarEndomorphismRingHom (g.comp f) K hX hH n h) ≫
        homologyMap (extensionCompComplexIso f g K).hom n =
      homologyMap (extensionCompComplexIso f g K).hom n ≫
        ModuleCat.ofHom (scalarEndomorphismRingHom g ((extension f).obj K)
          (intermediate_terms_flat f K hX) (intermediate_homology_flat f K hX hH) n
          (scalarEndomorphismRingHom f K hX hH n h)) := by
  rw [← successiveHomologyMap_eq_scalarHomologyMap]
  exact scalarHomologyMap_tower f g K hX hH K hX hH n (ModuleCat.ofHom h)

end HomologicalComplex.ScalarBaseChange
