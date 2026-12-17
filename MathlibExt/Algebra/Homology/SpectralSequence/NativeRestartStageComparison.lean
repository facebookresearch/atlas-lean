/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeRestartPageCharts
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStageMaps

/-!
# Finite restart comparisons over the original native stage projection

The original cycle stage at `N + k` maps to the restarted cycle stage at `k`.
Together with its original inclusion into stage `N`, this map forms a pullback
square over the original epic projection to page `r₀ + N`.

The comparison is constructed from the native successor pullbacks. Pullback
pasting and the original successor homology isomorphisms earn its projection
equation and epimorphism; no desired stage isomorphism is given as input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original later cycle stage includes in stage `N` through the native
subobject presentations and their actual containment. -/
def nativeRestartStageDrop (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeStage E pq (N + k)).Z ⟶ (nativeStage E pq N).Z :=
  (Subobject.underlyingIso (nativeStage E pq (N + k)).inclusion).inv ≫
    Subobject.ofLE _ _ (nativeCycles_antitone E pq (Nat.le_add_right N k)) ≫
      (Subobject.underlyingIso (nativeStage E pq N).inclusion).hom

instance nativeRestartStageDrop_mono (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Mono (nativeRestartStageDrop E pq N k) := by
  dsimp [nativeRestartStageDrop]
  infer_instance

@[reassoc (attr := simp)]
theorem nativeRestartStageDrop_inclusion
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).inclusion =
      (nativeStage E pq (N + k)).inclusion := by
  simp only [nativeRestartStageDrop, Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow,
    Subobject.underlyingIso_arrow]

@[simp]
theorem nativeRestartStageDrop_zero (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    nativeRestartStageDrop E pq N 0 = 𝟙 _ := by
  simp [nativeRestartStageDrop, Subobject.ofLE_refl]

/-- Dropping a native successor first takes its original pullback projection. -/
theorem nativeRestartStageDrop_succ (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    nativeRestartStageDrop E pq N (k + 1) =
      nativeStageTransition E pq (N + k) ≫ nativeRestartStageDrop E pq N k := by
  apply (cancel_mono (nativeStage E pq N).inclusion).1
  rw [nativeRestartStageDrop_inclusion, Category.assoc, nativeRestartStageDrop_inclusion]
  exact (nativeStageTransition_inclusion E pq (N + k)).symm

private theorem pullbackMap_left_square
    {W X Y Z S T : C} (f₁ : W ⟶ S) (f₂ : X ⟶ S) (g₁ : Y ⟶ T) (g₂ : Z ⟶ T)
    (a : W ⟶ Y) (b : X ≅ Z) (d : S ≅ T)
    (hf : f₁ ≫ d.hom = a ≫ g₁) (hg : f₂ ≫ d.hom = b.hom ≫ g₂) :
    IsPullback (pullback.fst f₁ f₂)
      (pullback.map f₁ f₂ g₁ g₂ a b.hom d.hom hf hg) a (pullback.fst g₁ g₂) := by
  let m := pullback.map f₁ f₂ g₁ g₂ a b.hom d.hom hf hg
  have h : IsPullback (pullback.fst f₁ f₂) (pullback.snd f₁ f₂ ≫ b.hom)
      (f₁ ≫ d.hom) g₂ := by
    apply (IsPullback.of_hasPullback f₁ f₂).of_iso
      (Iso.refl _) (Iso.refl _) b d
    · simp
    · simp
    · simp
    · exact hg
  have outer : IsPullback (m ≫ pullback.snd g₁ g₂) (pullback.fst f₁ f₂)
      g₂ (a ≫ g₁) := by
    simpa only [m, pullback.map, pullback.lift_snd, hf] using h.flip
  exact (outer.of_right (by simp [m, pullback.map])
    (IsPullback.of_hasPullback g₁ g₂).flip).flip

/-- A finite restart comparison retains the original epic quotient projection
and is a pullback over the original projection from stage `N`. -/
structure NativeRestartComparison (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) where
  hom : (nativeStage E pq (N + k)).Z ⟶
    (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).Z
  projection_comm : hom ≫
      (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection ≫
        (nativeRestartPageXIso E pq N k).hom = (nativeStage E pq (N + k)).projection
  isPullback : IsPullback (nativeRestartStageDrop E pq N k) hom
    (nativeStage E pq N).projection
      ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
        (nativeRestartPageXIso E pq N 0).hom)

/-- The finite comparison is obtained from native pullback maps and pasting. -/
def nativeRestartStageComparison (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    ∀ k, NativeRestartComparison E pq N k
  | 0 =>
    { hom := (nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv
      projection_comm := by
        change ((nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv) ≫
          𝟙 _ ≫ (nativeRestartPageXIso E pq N 0).hom = _
        simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Category.comp_id]
      isPullback := by
        rw [nativeRestartStageDrop_zero]
        change IsPullback (𝟙 _)
          ((nativeStage E pq N).projection ≫ (nativeRestartPageXIso E pq N 0).inv)
          (nativeStage E pq N).projection (𝟙 _ ≫ (nativeRestartPageXIso E pq N 0).hom)
        exact IsPullback.of_horiz_isIso ⟨by simp [Category.assoc]⟩ }
  | k + 1 =>
    let q := nativeRestartStageComparison E pq N k
    let A := E.page (r₀ + ((N + k : ℕ) : ℤ)) (by omega)
    let B := (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)
    have hp : (nativeStage E pq (N + k)).projection ≫
        (nativeRestartPageXIso E pq N k).inv = q.hom ≫
          (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection := by
      apply (cancel_mono (nativeRestartPageXIso E pq N k).hom).1
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact q.projection_comm.symm
    have hi : A.iCycles pq ≫ (nativeRestartPageXIso E pq N k).inv =
        (nativeRestartCyclesIso E pq N k).inv ≫ B.iCycles pq :=
      (nativeRestartCyclesIso_inv_iCycles E pq N k).symm
    let m := pullback.map (nativeStage E pq (N + k)).projection (A.iCycles pq)
      (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection
      (B.iCycles pq) q.hom (nativeRestartCyclesIso E pq N k).inv
      (nativeRestartPageXIso E pq N k).inv hp hi
    { hom := m
      projection_comm := by
        change m ≫ (pullback.snd _ _ ≫ B.homologyπ pq ≫
            ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).iso
              ((r₀ + (N : ℤ)) + (k : ℤ)) ((r₀ + (N : ℤ)) + ((k + 1 : ℕ) : ℤ)) pq
              (by omega) (by omega)).hom) ≫ (nativeRestartPageXIso E pq N (k + 1)).hom =
          pullback.snd _ _ ≫ A.homologyπ pq ≫
            (E.iso (r₀ + ((N + k : ℕ) : ℤ)) (r₀ + ((N + (k + 1) : ℕ) : ℤ)) pq
              (by omega) (by omega)).hom
        simp only [m, pullback.map, Category.assoc, pullback.lift_snd_assoc]
        rw [nativeRestart_iso_hom]
        simp only [nativeRestartCyclesIso_inv_homologyπ_assoc,
          Category.assoc, Iso.inv_hom_id_assoc]
      isPullback := by
        have top := pullbackMap_left_square
          (nativeStage E pq (N + k)).projection (A.iCycles pq)
          (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection
          (B.iCycles pq) q.hom (nativeRestartCyclesIso E pq N k).symm
            (nativeRestartPageXIso E pq N k).symm hp hi
        have pasted := top.paste_horiz q.isPullback
        change IsPullback
          (nativeStageTransition E pq (N + k) ≫ nativeRestartStageDrop E pq N k) m
          (nativeStage E pq N).projection
          (pullback.fst _ _ ≫
            ((nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
              (nativeRestartPageXIso E pq N 0).hom)) at pasted
        simpa only [← nativeRestartStageDrop_succ, ← Category.assoc] using pasted }

/-- The comparison is epic because its square is a pullback of the original
epic native projection at stage `N`. -/
instance nativeRestartStageComparison_epi
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    Epi (nativeRestartStageComparison E pq N k).hom :=
  Abelian.epi_snd_of_isLimit _ _ (nativeRestartStageComparison E pq N k).isPullback.isLimit

@[reassoc (attr := simp)]
theorem nativeRestartStageComparison_projection
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartStageComparison E pq N k).hom ≫
        (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).projection ≫
          (nativeRestartPageXIso E pq N k).hom = (nativeStage E pq (N + k)).projection :=
  (nativeRestartStageComparison E pq N k).projection_comm

@[reassoc (attr := simp)]
theorem nativeRestartStageComparison_inclusion
    (E : SpectralSequence C c r₀) (pq : κ) (N k : ℕ) :
    (nativeRestartStageComparison E pq N k).hom ≫
        (nativeStage (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq k).inclusion ≫
          (nativeRestartPageXIso E pq N 0).hom =
      nativeRestartStageDrop E pq N k ≫ (nativeStage E pq N).projection := by
  simpa only [Category.assoc] using (nativeRestartStageComparison E pq N k).isPullback.w.symm

end CategoryTheory.SpectralSequence
