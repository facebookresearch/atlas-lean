/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Maps determined by the right square of short exact sequences

The left map of a morphism into a short exact sequence is determined by
the middle map and the original right square. Native kernel universality
constructs it, proves uniqueness and naturality, and gives an isomorphism
when the two supplied right components are isomorphisms. This applies to
Milnor sequences whose middle and right coefficient comparisons are
computed independently of the connecting map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T U : ShortComplex C}

/-- Kernel universality determines the actual left map from an original right square. -/
def rightDeterminedLeft (hT : T.ShortExact)
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) (w : b ≫ T.g = S.g ≫ c) :
    S.X₁ ⟶ T.X₁ :=
  hT.fIsKernel.lift (KernelFork.ofι (S.f ≫ b) (by
    rw [Category.assoc, w, ← Category.assoc, S.zero, zero_comp]))

/-- The constructed left map retains the original middle square. -/
@[reassoc (attr := simp)]
theorem rightDeterminedLeft_f (hT : T.ShortExact)
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) (w : b ≫ T.g = S.g ≫ c) :
    rightDeterminedLeft hT b c w ≫ T.f = S.f ≫ b :=
  Fork.IsLimit.lift_ι _

/-- The actual right square extends uniquely to a morphism of short complexes. -/
def rightDeterminedMap (hT : T.ShortExact)
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) (w : b ≫ T.g = S.g ≫ c) : S ⟶ T where
  τ₁ := rightDeterminedLeft hT b c w
  τ₂ := b
  τ₃ := c
  comm₁₂ := rightDeterminedLeft_f hT b c w
  comm₂₃ := w

/-- Any original map with the same right components is the kernel-determined map. -/
theorem rightDeterminedMap_unique (hT : T.ShortExact) (φ : S ⟶ T) :
    rightDeterminedMap hT φ.τ₂ φ.τ₃ φ.comm₂₃ = φ := by
  haveI : Mono T.f := hT.mono_f
  apply hom_ext
  · apply (cancel_mono T.f).1
    rw [rightDeterminedLeft_f, φ.comm₁₂]
  · rfl
  · rfl

/-- Changing proof witnesses for the same right square does not change the left map. -/
theorem rightDeterminedLeft_independent (hT hT' : T.ShortExact)
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃)
    (w w' : b ≫ T.g = S.g ≫ c) :
    rightDeterminedLeft hT b c w = rightDeterminedLeft hT' b c w' := by
  haveI : Mono T.f := hT.mono_f
  apply (cancel_mono T.f).1
  rw [rightDeterminedLeft_f, rightDeterminedLeft_f]

/-- The identity right square gives the original identity map. -/
@[simp]
theorem rightDeterminedMap_id (hS : S.ShortExact) :
    rightDeterminedMap hS (𝟙 _) (𝟙 _) (by simp) = 𝟙 S :=
  rightDeterminedMap_unique hS (𝟙 S)

/-- Two original right squares compose with their uniquely determined left maps. -/
theorem rightDeterminedMap_comp (hT : T.ShortExact) (hU : U.ShortExact)
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) (w : b ≫ T.g = S.g ≫ c)
    (b' : T.X₂ ⟶ U.X₂) (c' : T.X₃ ⟶ U.X₃) (w' : b' ≫ U.g = T.g ≫ c') :
    rightDeterminedMap hU (b ≫ b') (c ≫ c')
        (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc]) =
      rightDeterminedMap hT b c w ≫ rightDeterminedMap hU b' c' w' :=
  rightDeterminedMap_unique hU
    (rightDeterminedMap hT b c w ≫ rightDeterminedMap hU b' c' w')

/-- Isomorphisms on the original middle and right terms give an actual sequence isomorphism. -/
def rightDeterminedIso (hS : S.ShortExact) (hT : T.ShortExact)
    (b : S.X₂ ≅ T.X₂) (c : S.X₃ ≅ T.X₃)
    (w : b.hom ≫ T.g = S.g ≫ c.hom) : S ≅ T where
  hom := rightDeterminedMap hT b.hom c.hom w
  inv := rightDeterminedMap hS b.inv c.inv (by
    apply (cancel_mono c.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← w, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  hom_inv_id := by
    haveI : Mono S.f := hS.mono_f
    apply hom_ext
    · apply (cancel_mono S.f).1
      change (rightDeterminedLeft hT b.hom c.hom w ≫
        rightDeterminedLeft hS b.inv c.inv _) ≫ S.f = (𝟙 S.X₁) ≫ S.f
      rw [Category.assoc, rightDeterminedLeft_f, ← Category.assoc,
        rightDeterminedLeft_f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · exact b.hom_inv_id
    · exact c.hom_inv_id
  inv_hom_id := by
    haveI : Mono T.f := hT.mono_f
    apply hom_ext
    · apply (cancel_mono T.f).1
      change (rightDeterminedLeft hS b.inv c.inv _ ≫
        rightDeterminedLeft hT b.hom c.hom w) ≫ T.f = (𝟙 T.X₁) ≫ T.f
      rw [Category.assoc, rightDeterminedLeft_f, ← Category.assoc,
        rightDeterminedLeft_f, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · exact b.inv_hom_id
    · exact c.inv_hom_id

/-- A coefficient or model square on the two right terms forces the same square on the left. -/
theorem rightDeterminedMap_square
    {S' T' : ShortComplex C} (hT : T.ShortExact) (hT' : T'.ShortExact)
    (φ : S ⟶ S') (ψ : T ⟶ T')
    (b : S.X₂ ⟶ T.X₂) (c : S.X₃ ⟶ T.X₃) (w : b ≫ T.g = S.g ≫ c)
    (b' : S'.X₂ ⟶ T'.X₂) (c' : S'.X₃ ⟶ T'.X₃) (w' : b' ≫ T'.g = S'.g ≫ c')
    (hb : φ.τ₂ ≫ b' = b ≫ ψ.τ₂) (hc : φ.τ₃ ≫ c' = c ≫ ψ.τ₃) :
    φ ≫ rightDeterminedMap hT' b' c' w' =
      rightDeterminedMap hT b c w ≫ ψ := by
  haveI : Mono T'.f := hT'.mono_f
  apply hom_ext
  · apply (cancel_mono T'.f).1
    change (φ.τ₁ ≫ rightDeterminedLeft hT' b' c' w') ≫ T'.f =
      (rightDeterminedLeft hT b c w ≫ ψ.τ₁) ≫ T'.f
    calc
      _ = (S.f ≫ φ.τ₂) ≫ b' := by
        rw [Category.assoc, rightDeterminedLeft_f, ← Category.assoc, φ.comm₁₂]
      _ = (S.f ≫ b) ≫ ψ.τ₂ := by rw [Category.assoc, hb, ← Category.assoc]
      _ = _ := by
        symm
        rw [Category.assoc, ψ.comm₁₂, ← Category.assoc, rightDeterminedLeft_f]
  · exact hb
  · exact hc

end CategoryTheory.ShortComplex
