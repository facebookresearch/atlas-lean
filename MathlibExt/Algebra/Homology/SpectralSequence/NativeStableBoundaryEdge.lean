/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeBoundaryStabilization
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageMaps
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps

/-! # The genuine native infinity edge into an actual boundary-stable finite page -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Genuine infinity cycles have the original finite-stage page projection. -/
def nativeInfinityCyclesFiniteProjection (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    (nativeInfinityCycles E pq : C) ⟶ (E.page (r₀ + (N : ℤ)) (by omega)).X pq :=
  nativeInfinityCyclesToStage E pq N ≫ nativeFinitePageProjection E pq N

/-- The original cycle intersection-to-finite-stage maps preserve native spectral-sequence
morphisms. -/
theorem nativeInfinityCyclesToStage_naturality
    {E F : SpectralSequence C c r₀} (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeInfinityCyclesMap φ pq ≫ nativeInfinityCyclesToStage F pq N =
      nativeInfinityCyclesToStage E pq N ≫ nativeCyclesMap φ pq N := by
  apply (cancel_mono (nativeCycles F pq N).arrow).1
  simp only [nativeInfinityCyclesToStage, Category.assoc, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc, nativeInfinityCyclesMap_arrow, nativeCyclesMap_arrow]

@[reassoc (attr := simp)]
theorem nativeInfinityCyclesFiniteProjection_naturality
    {E F : SpectralSequence C c r₀} (φ : E ⟶ F) (pq : κ) (N : ℕ) :
    nativeInfinityCyclesMap φ pq ≫ nativeInfinityCyclesFiniteProjection F pq N =
      nativeInfinityCyclesFiniteProjection E pq N ≫
        (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq := by
  unfold nativeInfinityCyclesFiniteProjection
  rw [← Category.assoc, nativeInfinityCyclesToStage_naturality, Category.assoc,
    nativeFinitePageProjection_naturality, ← Category.assoc]

variable (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ)
  (hIn : ∀ k, N ≤ k → ∀ i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0)

include hIn in
/-- The stabilized genuine boundary union has zero image under the original finite projection. -/
theorem nativeInfinityStableCyclesProjection_zero :
    nativeInfinityBoundaryInclusion E pq ≫ nativeInfinityCyclesFiniteProjection E pq N = 0 := by
  unfold nativeInfinityCyclesFiniteProjection nativeInfinityCyclesToStage
  rw [← Category.assoc, nativeInfinityBoundaryInclusion, Subobject.ofLE_comp_ofLE,
    nativeInfinityBoundaries_eq_of_incoming_zero E pq N hIn]
  exact nativeBoundaryInclusion_projection E pq N

/-- The genuine infinity edge is the actual native cokernel descent through a
finite stage where the original incoming boundaries have stabilized. -/
def nativeInfinityStableEdge :
    nativeInfinityPage E pq ⟶ (E.page (r₀ + (N : ℤ)) (by omega)).X pq :=
  cokernel.desc _ (nativeInfinityCyclesFiniteProjection E pq N)
    (nativeInfinityStableCyclesProjection_zero E pq N hIn)

@[reassoc (attr := simp)]
theorem nativeInfinityStableEdge_projection :
    nativeInfinityPageProjection E pq ≫ nativeInfinityStableEdge E pq N hIn =
      nativeInfinityCyclesFiniteProjection E pq N := cokernel.π_desc _ _ _

include hIn in
/-- The stabilized genuine boundary is exactly the kernel of the original
cycle intersection-to-finite-page projection. -/
theorem nativeInfinityStableCyclesProjection_exact :
    (ShortComplex.mk _ _ (nativeInfinityStableCyclesProjection_zero E pq N hIn)).Exact := by
  let A := nativeInfinityCycles E pq
  let Z := nativeCycles E pq N
  let B := nativeBoundaries E pq N
  have hAZ : A ≤ Z := iInf_le (nativeCycles E pq) N
  have hBA : B ≤ A := le_iInf (nativeBoundaries_le_cycles_all E pq N)
  have hs : IsPullback (𝟙 (B : C)) (Subobject.ofLE B A hBA)
      (nativeBoundaryInclusion E pq N) (Subobject.ofLE A Z hAZ) :=
    IsPullback.of_horiz_isIso_mono
      ⟨by simp only [Category.id_comp, Subobject.ofLE_comp_ofLE, nativeBoundaryInclusion]⟩
  have hk : kernelSubobject (Subobject.ofLE A Z hAZ ≫ nativeFinitePageProjection E pq N) =
      Subobject.mk (Subobject.ofLE B A hBA) := by
    rw [← Subobject.pullback_kernelSubobject, nativeFinitePageProjection_kernelSubobject,
      Subobject.pullback_obj_mk hs]
  apply (ShortComplex.exact_iff_image_eq_kernel
    (ShortComplex.mk _ _ (nativeInfinityStableCyclesProjection_zero E pq N hIn))).2
  change imageSubobject (Subobject.ofLE (nativeInfinityBoundaries E pq) A _) =
    kernelSubobject (Subobject.ofLE A Z hAZ ≫ nativeFinitePageProjection E pq N)
  rw [nativeInfinityBoundaries_eq_of_incoming_zero E pq N hIn, imageSubobject_mono, hk]

/-- The genuine native infinity edge is monic into the actual boundary-stable finite page. -/
instance nativeInfinityStableEdge_mono : Mono (nativeInfinityStableEdge E pq N hIn) :=
  (ShortComplex.exact_iff_mono_cokernel_desc
    (ShortComplex.mk _ _ (nativeInfinityStableCyclesProjection_zero E pq N hIn))).1
    (nativeInfinityStableCyclesProjection_exact E pq N hIn)

/-- The actual boundary-stable infinity edge preserves every native spectral-sequence morphism. -/
theorem nativeInfinityStableEdge_naturality {F : SpectralSequence C c r₀} (φ : E ⟶ F)
    (hInF : ∀ k, N ≤ k → ∀ i, (F.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0) :
    nativeInfinityMap φ pq ≫ nativeInfinityStableEdge F pq N hInF =
      nativeInfinityStableEdge E pq N hIn ≫ (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [Category.assoc, nativeInfinityPageProjection_map_assoc,
    nativeInfinityStableEdge_projection, nativeInfinityStableEdge_projection_assoc,
    nativeInfinityCyclesFiniteProjection_naturality]

end CategoryTheory.SpectralSequence
