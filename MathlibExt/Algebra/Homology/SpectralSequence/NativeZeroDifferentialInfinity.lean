/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageAnnihilation

/-! # Genuine native infinity at a pole with vanishing actual differentials -/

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

variable (E : SpectralSequence C c r₀) (pq : κ)

section ZeroDifferentials

variable (hIn : ∀ k i, (E.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0)
  (hOut : ∀ k j, (E.page (r₀ + (k : ℤ)) (by omega)).d pq j = 0)

include hIn hOut

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- Zero actual incoming and outgoing differentials make all original finite
stage inclusions and projections isomorphisms. -/
theorem nativeStage_isIso_of_zero_differentials (k : ℕ) :
    IsIso (nativeStage E pq k).inclusion ∧ IsIso (nativeStage E pq k).projection := by
  induction k with
  | zero =>
    constructor <;> change IsIso (𝟙 _) <;> infer_instance
  | succ k ih =>
    let K := E.page (r₀ + (k : ℤ)) (by omega)
    letI := ih.1
    letI := ih.2
    letI : IsIso (K.iCycles pq) :=
      (K.sc pq).isIso_iCycles (hOut k ((c (r₀ + (k : ℤ))).next pq))
    letI : IsIso (K.homologyπ pq) :=
      (K.sc pq).isIso_homologyπ (hIn k ((c (r₀ + (k : ℤ))).prev pq))
    constructor
    · change IsIso (pullback.fst (nativeStage E pq k).projection (K.iCycles pq) ≫
        (nativeStage E pq k).inclusion)
      infer_instance
    · change IsIso (pullback.snd (nativeStage E pq k).projection (K.iCycles pq) ≫
        K.homologyπ pq ≫ (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
          (by omega) (by omega)).hom)
      infer_instance

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- At a pole with zero actual differentials, every original finite cycle subobject is top. -/
theorem nativeCycles_eq_top_of_zero_differentials (k : ℕ) : nativeCycles E pq k = ⊤ := by
  letI := (nativeStage_isIso_of_zero_differentials E pq hIn hOut k).1
  exact Subobject.mk_eq_top_of_isIso _

omit [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] in
/-- At a pole with zero actual differentials, every original finite boundary subobject is zero. -/
theorem nativeBoundaries_eq_bot_of_zero_differentials (k : ℕ) :
    nativeBoundaries E pq k = ⊥ := by
  letI := (nativeStage_isIso_of_zero_differentials E pq hIn hOut k).2
  have hk : kernel.ι (nativeStage E pq k).projection = 0 := by
    apply (cancel_mono (nativeStage E pq k).projection).1
    rw [kernel.condition, zero_comp]
  apply Subobject.mk_eq_bot_iff_zero.2
  rw [hk, zero_comp]

theorem nativeInfinityCycles_eq_top_of_zero_differentials : nativeInfinityCycles E pq = ⊤ := by
  simp only [nativeInfinityCycles, nativeCycles_eq_top_of_zero_differentials E pq hIn hOut,
    iInf_const]

theorem nativeInfinityBoundaries_eq_bot_of_zero_differentials :
    nativeInfinityBoundaries E pq = ⊥ := by
  simp only [nativeInfinityBoundaries,
    nativeBoundaries_eq_bot_of_zero_differentials E pq hIn hOut, iSup_const]

/-- The actual infinity projection is an isomorphism when all actual pole differentials vanish. -/
theorem nativeInfinityPageProjection_isIso_of_zero_differentials :
    IsIso (nativeInfinityPageProjection E pq) := by
  have hb : nativeInfinityBoundaryInclusion E pq = 0 := by
    apply (cancel_mono (nativeInfinityCycles E pq).arrow).1
    rw [nativeInfinityBoundaryInclusion_arrow,
      nativeInfinityBoundaries_eq_bot_of_zero_differentials E pq hIn hOut,
      Subobject.bot_arrow, zero_comp]
  change IsIso (cokernel.π (nativeInfinityBoundaryInclusion E pq))
  rw [hb]
  infer_instance

/-- The genuine infinity cycle inclusion is an isomorphism under the same actual differential
laws. -/
theorem nativeInfinityCyclesArrow_isIso_of_zero_differentials :
    IsIso (nativeInfinityCycles E pq).arrow :=
  (Subobject.isIso_arrow_iff_eq_top _).2
    (nativeInfinityCycles_eq_top_of_zero_differentials E pq hIn hOut)

/-- The genuine native infinity page at a pole with zero actual differentials
identifies with its original initial-page object. -/
def nativeInfinityIsoOfZeroDifferentials :
    nativeInfinityPage E pq ≅ (E.page (r₀ + (0 : ℕ)) (by omega)).X pq := by
  letI := nativeInfinityPageProjection_isIso_of_zero_differentials E pq hIn hOut
  letI := nativeInfinityCyclesArrow_isIso_of_zero_differentials E pq hIn hOut
  exact (asIso (nativeInfinityPageProjection E pq)).symm ≪≫
    asIso (nativeInfinityCycles E pq).arrow

@[reassoc (attr := simp)]
theorem nativeInfinityIsoOfZeroDifferentials_projection :
    nativeInfinityPageProjection E pq ≫ (nativeInfinityIsoOfZeroDifferentials E pq hIn hOut).hom =
      (nativeInfinityCycles E pq).arrow := by
  letI := nativeInfinityPageProjection_isIso_of_zero_differentials E pq hIn hOut
  letI := nativeInfinityCyclesArrow_isIso_of_zero_differentials E pq hIn hOut
  change nativeInfinityPageProjection E pq ≫
    (inv (nativeInfinityPageProjection E pq) ≫ (nativeInfinityCycles E pq).arrow) = _
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- The original initial-page identification is natural for every actual native
spectral-sequence morphism between poles with zero differentials. -/
theorem nativeInfinityIsoOfZeroDifferentials_naturality
    {F : SpectralSequence C c r₀} (φ : E ⟶ F)
    (hInF : ∀ k i, (F.page (r₀ + (k : ℤ)) (by omega)).d i pq = 0)
    (hOutF : ∀ k j, (F.page (r₀ + (k : ℤ)) (by omega)).d pq j = 0) :
    nativeInfinityMap φ pq ≫ (nativeInfinityIsoOfZeroDifferentials F pq hInF hOutF).hom =
      (nativeInfinityIsoOfZeroDifferentials E pq hIn hOut).hom ≫
        (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq := by
  apply (cancel_epi (nativeInfinityPageProjection E pq)).1
  simp only [Category.assoc, nativeInfinityPageProjection_map_assoc,
    nativeInfinityIsoOfZeroDifferentials_projection,
    nativeInfinityIsoOfZeroDifferentials_projection_assoc, nativeInfinityCyclesMap_arrow]

end ZeroDifferentials

/-- Initial-page three/four annihilation and actual incoming support earn the
genuine native infinity-pole identification. -/
def nativeInfinityThreeFourPoleIso
    (h₃ : (3 : ℤ) • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) = 0)
    (h₄ : ∀ k j, (c (r₀ + (k : ℤ))).Rel pq j →
      (4 : ℤ) • 𝟙 ((E.page (r₀ + (0 : ℕ)) (by omega)).X j) = 0)
    (hIncoming : ∀ k i, (c (r₀ + (k : ℤ))).Rel i pq →
      IsZero ((E.page (r₀ + (0 : ℕ)) (by omega)).X i)) :
    nativeInfinityPage E pq ≅ (E.page (r₀ + (0 : ℕ)) (by omega)).X pq :=
  nativeInfinityIsoOfZeroDifferentials E pq
    (nativePole_incoming_zero_of_initial_support E pq hIncoming)
    (nativePole_outgoing_zero_of_three_four E pq h₃ h₄)

end CategoryTheory.SpectralSequence
