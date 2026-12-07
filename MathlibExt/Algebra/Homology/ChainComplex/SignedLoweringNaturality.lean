/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.SignedLowering

/-!
# Naturality of signed degree-lowering maps

A square of degree-lowering component maps gives a square of the
native degree-one cocycles. The native cocycle/shift equivalence
and homology shift sequence transport it to shifted chain maps
and to the actual homology objects of the original chain complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex.HomComplex

universe u v

namespace ChainComplex.SignedLowering

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {K L K₁ L₁ : ChainComplex C ℕ}
  (f : ∀ n : ℕ, K.X (n + 1) ⟶ L.X n)
  (f₁ : ∀ n : ℕ, K₁.X (n + 1) ⟶ L₁.X n)
  (hf : ∀ n : ℕ, K.d (n + 2) (n + 1) ≫ f n + f (n + 1) ≫ L.d (n + 1) n = 0)
  (hf₁ : ∀ n : ℕ, K₁.d (n + 2) (n + 1) ≫ f₁ n + f₁ (n + 1) ≫ L₁.d (n + 1) n = 0)
  (φ : K ⟶ K₁) (ψ : L ⟶ L₁)
  (hmap : ∀ n : ℕ, f n ≫ ψ.f n = φ.f (n + 1) ≫ f₁ n)

local notation "e" => ComplexShape.embeddingDownNat

/-- The actual component square becomes the native cocycle naturality square. -/
theorem cocycle_naturality :
    (cocycle K L f hf).postcomp (HomologicalComplex.extendMap ψ e) =
      (cocycle K₁ L₁ f₁ hf₁).precomp (HomologicalComplex.extendMap φ e) := by
  apply Cocycle.ext
  apply Cochain.ext
  intro p q hpq
  change ((cochain K L f).comp (Cochain.ofHom (HomologicalComplex.extendMap ψ e))
    (add_zero (1 : ℤ))).v p q hpq =
      ((Cochain.ofHom (HomologicalComplex.extendMap φ e)).comp (cochain K₁ L₁ f₁)
        (zero_add (1 : ℤ))).v p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.ofHom_v]
  by_cases hp : ∃ n : ℕ, e.f (n + 1) = p
  · obtain ⟨n, hn⟩ := hp
    have hq : e.f n = q := by
      change -((n + 1 : ℕ) : ℤ) = p at hn
      change -(n : ℤ) = q
      omega
    rw [cochain_v K L f n hn hq, cochain_v K₁ L₁ f₁ n hn hq,
      HomologicalComplex.extendMap_f ψ e hq, HomologicalComplex.extendMap_f φ e hn]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (f n), hmap n]
    simp only [Category.assoc]
  · rw [cochain_v_zero K L f hpq (not_exists.mp hp),
      cochain_v_zero K₁ L₁ f₁ hpq (not_exists.mp hp), zero_comp, comp_zero]

/-- The native shifted chain maps retain the same naturality square, including the degree-one shift on ψ. -/
@[reassoc]
theorem shiftedMap_naturality :
    shiftedMap K L f hf ≫ (HomologicalComplex.extendMap ψ e)⟦(1 : ℤ)⟧' =
      HomologicalComplex.extendMap φ e ≫ shiftedMap K₁ L₁ f₁ hf₁ := by
  have h := congrArg Cocycle.equivHomShift.symm
    (cocycle_naturality f f₁ hf hf₁ φ ψ hmap)
  rw [Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp] at h
  exact h

section Homology

variable [CategoryWithHomology C]

/-- The native degree-lowering homology maps commute with the original chain maps. -/
@[reassoc]
theorem homologyMap_naturality (n : ℕ) :
    homologyMap K L f hf n ≫ HomologicalComplex.homologyMap ψ n =
      HomologicalComplex.homologyMap φ (n + 1) ≫ homologyMap K₁ L₁ f₁ hf₁ n := by
  let p : ℤ := -((n + 1 : ℕ) : ℤ)
  let q : ℤ := -(n : ℤ)
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hshift := congrArg (fun g => H.shiftMap g p q (show (1 : ℤ) + p = q from by
      dsimp [p, q]; omega)) (shiftedMap_naturality f f₁ hf hf₁ φ ψ hmap)
  rw [Functor.shiftMap_comp, Functor.shiftMap_comp'] at hshift
  apply (cancel_epi (K.extendHomologyIso e (show e.f (n + 1) = p from rfl)).hom).1
  dsimp only [homologyMap]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← HomologicalComplex.extendHomologyIso_hom_naturality ψ e
      (show e.f n = q from rfl),
    ← HomologicalComplex.extendHomologyIso_hom_naturality φ e
      (show e.f (n + 1) = p from rfl)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (fun g => g ≫ (L₁.extendHomologyIso e (show e.f n = q from rfl)).hom) hshift

end Homology

end ChainComplex.SignedLowering
