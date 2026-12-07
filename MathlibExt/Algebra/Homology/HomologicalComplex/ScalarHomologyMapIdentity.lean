/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionIdentity
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyEndomorphism

/-!
# Identity coherence for arbitrary native homology arrows

The actual identity scalar-extension complex comparison identifies
scalar transport of an arbitrary native homology arrow with that
original arrow. A chain representative is not required. Thus the
identity law also holds for the native homology endomorphism ring
homomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex.ScalarBaseChange

variable {R : Type u} [CommRing R]
local notation "Ch" => ChainComplex (ModuleCat.{max u v} R) ℕ

variable (K L : Ch)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
  (hLX : ∀ n : ℕ, Module.Flat R (L.X n))
  (hLH : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- Actual identity scalar transport retains every original native homology arrow. -/
@[reassoc]
theorem scalarHomologyMap_id_coherence (n : ℕ) (h : K.homology n ⟶ L.homology n) :
    scalarHomologyMap (RingHom.id R) K L hX hH hLX hLH n h ≫
        homologyMap (extensionIdComplexIso L).hom n =
      homologyMap (extensionIdComplexIso K).hom n ≫ h := by
  rw [scalarExtensionHomologyIso_id L hLX hLH,
    scalarExtensionHomologyIso_id K hX hH]
  simp only [scalarHomologyMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [(ModuleCat.ScalarBaseChange.extensionIdIso R).hom.naturality h]

/-- A native chain map has the same actual identity scalar-extension homology map. -/
@[reassoc]
theorem scalarHomologyMap_id_chain_coherence (h : K ⟶ L) (n : ℕ) :
    homologyMap ((extension (RingHom.id R)).map h) n ≫
        homologyMap (extensionIdComplexIso L).hom n =
      homologyMap (extensionIdComplexIso K).hom n ≫ homologyMap h n := by
  rw [← scalarHomologyMap_homologyMap (RingHom.id R) K L hX hH hLX hLH h n]
  exact scalarHomologyMap_id_coherence K L hX hH hLX hLH n (homologyMap h n)

/-- The actual identity scalar endomorphism homomorphism is the original ring under native cancellation. -/
theorem scalarEndomorphismRingHom_id_coherence (n : ℕ) (h : Module.End R (K.homology n)) :
    ModuleCat.ofHom (scalarEndomorphismRingHom (RingHom.id R) K hX hH n h) ≫
        homologyMap (extensionIdComplexIso K).hom n =
      homologyMap (extensionIdComplexIso K).hom n ≫ ModuleCat.ofHom h :=
  scalarHomologyMap_id_coherence K K hX hH hX hH n (ModuleCat.ofHom h)

end HomologicalComplex.ScalarBaseChange
