/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeInjectiveSingleComputation
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleShortExactTriangle
import Mathlib.Tactic

/-!
# The original right-derived connecting sequence from native single triangles

The native bounded-below right-derived functor maps the distinguished single triangle of
an original short exact sequence to a distinguished triangle. Its homology sequence is
transported through the original injective single computations to ordinary right derived
functors. The connecting map, its zero composite and its exactness are constructed together.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Every original short exact sequence has the actual ordinary right-derived
right connecting sequence, with a constructed zero composite and exactness. -/
theorem nativeRightDerivedExactRight (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    ∃ δ : (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁,
      ∃ w : (F.rightDerived n).map S.g ≫ δ = 0, (ShortComplex.mk _ _ w).Exact := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard C
  letI : HasDerivedCategory D := HasDerivedCategory.standard D
  letI : EnoughInjectives C := {
    presentation X := ⟨{
      J := (injectiveResolution X).cocomplex.X 0
      injective := inferInstance
      f := (injectiveResolution X).ι.f 0
      mono := inferInstance }⟩ }
  let T := hS.nativeSingleTrianglePlus
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor D 0
  have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
    hS.nativeSingleTrianglePlus_distinguished
  have hn : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  have hz : (H.shift (n : ℤ)).map T.mor₂ ≫ δH = 0 :=
    H.comp_homologySequenceδ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  let B := ShortComplex.mk _ _ hz
  have hB : B.Exact :=
    H.homologySequence_exact₃ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  let I₁ := injectiveResolution S.X₁
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₁ := InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let e₂ := InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ := InjectiveResolution.nativeSingleComputation F I₃ n
  let φ := InjectiveResolution.desc S.g I₃ I₂
  have hφ := InjectiveResolution.desc_commutes_zero S.g I₃ I₂
  have hm := InjectiveResolution.nativeSingleComputation_hom_naturality
    F S.g I₂ I₃ φ hφ n
  change (H.shift (n : ℤ)).map T.mor₂ ≫ e₃.hom =
    e₂.hom ≫ (F.rightDerived n).map S.g at hm
  let δ := e₃.inv ≫ δH ≫ e₁.hom
  have w : (F.rightDerived n).map S.g ≫ δ = 0 := by
    change (F.rightDerived n).map S.g ≫ (e₃.inv ≫ δH ≫ e₁.hom) = 0
    apply (cancel_epi e₂.hom).1
    rw [← Category.assoc, ← hm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_zero]
    rw [← Category.assoc, hz, zero_comp]
  let A := ShortComplex.mk _ _ w
  have e : B ≅ A := ShortComplex.isoMk e₂ e₃ e₁ hm.symm (by
    change e₃.hom ≫ (e₃.inv ≫ δH ≫ e₁.hom) = δH ≫ e₁.hom
    simp only [Iso.hom_inv_id_assoc])
  exact ⟨δ, w, ShortComplex.exact_of_iso e hB⟩

end CategoryTheory.Functor
