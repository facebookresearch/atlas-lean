/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermKernelCokernelNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermTransgressionExact

/-!
# Naturality of the intrinsic five-term inclusion and projection

The genuine infinity-to-second-page kernel inclusion and the
second-page-to-infinity cokernel projection commute with the original
spectral-sequence morphism. These are the intrinsic halves of the
low-degree five-term maps, before their ordinary abutment edges.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {E F : SpectralSequence C integerCohomologicalShape 2}

/-- **Intrinsic five-term kernel inclusion square.** The genuine
infinity map at \((0,1)\) and the second-page map commute with the
original kernel inclusion, under the actual first-quadrant supports.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermKernelInclusion_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    nativeInfinityMap φ (0, 1) ≫ F.nativeFiveTermKernelInclusion hNegF hLowF =
      E.nativeFiveTermKernelInclusion hNegE hLowE ≫
        (φ.hom 2 (by decide)).f (0, 1) := by
  have h := nativeFiveTermInfinityKernelIso_naturality φ hNegE hLowE hNegF hLowF
  unfold nativeFiveTermKernelInclusion
  calc
    _ = (nativeInfinityMap φ (0, 1) ≫
        (F.nativeFiveTermInfinityKernelIso hNegF hLowF).hom) ≫
        kernel.ι F.nativeFiveTermTransgression := by simp only [Category.assoc]
    _ = ((E.nativeFiveTermInfinityKernelIso hNegE hLowE).hom ≫
        φ.nativeFiveTermTransgressionKernelMap) ≫ kernel.ι F.nativeFiveTermTransgression := by
      rw [h]
    _ = _ := by simp only [Category.assoc, nativeFiveTermTransgressionKernelMap_ι]

/-- **Intrinsic five-term cokernel projection square.** The
second-page map at \((2,0)\) and the genuine infinity map commute
with the original cokernel projection.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermCokernelProjection_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq)) :
    (φ.hom 2 (by decide)).f (2, 0) ≫ F.nativeFiveTermCokernelProjection hNegF hLowF =
      E.nativeFiveTermCokernelProjection hNegE hLowE ≫ nativeInfinityMap φ (2, 0) := by
  have h := nativeFiveTermInfinityCokernelIso_naturality φ hNegE hLowE hNegF hLowF
  let eE := E.nativeFiveTermInfinityCokernelIso hNegE hLowE
  let eF := F.nativeFiveTermInfinityCokernelIso hNegF hLowF
  have hi : φ.nativeFiveTermTransgressionCokernelMap ≫ eF.inv =
      eE.inv ≫ nativeInfinityMap φ (2, 0) := by
    have ht := congrArg (fun f => eE.inv ≫ f ≫ eF.inv) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  unfold nativeFiveTermCokernelProjection
  calc
    _ = ((φ.hom 2 (by decide)).f (2, 0) ≫
        cokernel.π F.nativeFiveTermTransgression) ≫ eF.inv := by
      simp only [Category.assoc]
    _ = (cokernel.π E.nativeFiveTermTransgression ≫
        φ.nativeFiveTermTransgressionCokernelMap) ≫ eF.inv := by
      rw [← nativeFiveTermTransgressionCokernelMap_π]
    _ = cokernel.π E.nativeFiveTermTransgression ≫
        (φ.nativeFiveTermTransgressionCokernelMap ≫ eF.inv) := by simp only [Category.assoc]
    _ = _ := by rw [hi]; simp only [Category.assoc]

end CategoryTheory.SpectralSequence
