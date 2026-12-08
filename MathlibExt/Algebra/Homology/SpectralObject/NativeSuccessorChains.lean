/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedSuccessorNaturality

/-!
# Finite composites of actual native homology successors

Compose the native term successors at each consecutive page, retaining
the actual equality chart for the integer page index. Bounds are given
on the original omitted intervals at every intermediate width.

The original bottom-to-cut representative commutes with every step.
It therefore identifies the resulting native composite with the
endpoint-derived comparison between the two endpoint widths. No
composite successor equation is supplied as an input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The original representative commutes with the native equality chart for a page index. -/
@[reassoc]
theorem endpointStepToPageAt_pageEq (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (pq : ℤ × ℤ) (h : r = s) :
    X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl ≫
        ((X.skeletalSpectralSequence).pageXIsoOfEq pq r s h hr).hom =
      X.endpointStepToPageAt s hs pq (pq.1 + pq.2) (-pq.1) rfl rfl := by
  subst s
  simp only [SpectralSequence.pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.comp_id]

/-- A finite composite of the actual native homology-successor term maps. -/
def nativeSuccessorChainIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    (N : ℕ) →
    (∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ))) →
    ((X.skeletalSpectralSequence).page r).X pq ≅
      ((X.skeletalSpectralSequence).page (r + (N : ℤ))).X pq
  | 0, _ => (X.skeletalSpectralSequence).pageXIsoOfEq pq r (r + (0 : ℤ)) (by omega) hr
  | N + 1, hb =>
    X.nativeSuccessorChainIso r hr pq N (fun j hj => hb j (by omega)) ≪≫
      X.nativeSuccessorIso (r + (N : ℤ)) (by omega) pq
        (hb N (by omega)) (by
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hb (N + 1) le_rfl) ≪≫
      (X.skeletalSpectralSequence).pageXIsoOfEq pq
        ((r + (N : ℤ)) + 1) (r + ((N + 1 : ℕ) : ℤ)) (by omega) (by omega)

/-- The literal original representative commutes with the finite native successor composite. -/
@[reassoc]
theorem endpointStepToPageAt_nativeChain (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (N : ℕ)
    (hb : ∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ))) :
    X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl ≫
        (X.nativeSuccessorChainIso r hr pq N hb).hom =
      X.endpointStepToPageAt (r + (N : ℤ)) (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl := by
  induction N generalizing hb with
  | zero =>
    dsimp only [nativeSuccessorChainIso]
    exact X.endpointStepToPageAt_pageEq r (r + (0 : ℤ)) hr (by omega) pq (by omega)
  | succ N ih =>
    let bN : ∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ)) :=
      fun j hj => hb j (by omega)
    let br := hb N (by omega)
    let bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) ((r + (N : ℤ)) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hb (N + 1) le_rfl
    dsimp only [nativeSuccessorChainIso, Iso.trans_hom]
    simp only [Category.assoc]
    rw [← Category.assoc (X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl),
      ih bN, Category.assoc,
      X.endpointStepToPageAt_nativeSuccessor_assoc (r + (N : ℤ)) (by omega) pq br bn]
    exact X.endpointStepToPageAt_pageEq ((r + (N : ℤ)) + 1)
      (r + ((N + 1 : ℕ) : ℤ)) (by omega) (by omega) pq (by omega)

/-- The finite native successor composite equals the endpoint-derived stabilized comparison. -/
theorem nativeSuccessorChainIso_eq_stabilizedPageIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (N : ℕ)
    (hb : ∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ))) :
    X.nativeSuccessorChainIso r hr pq N hb =
      X.stabilizedPageIso r (r + (N : ℤ)) hr (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl
        (by simpa only [Nat.cast_zero, add_zero] using hb 0 (Nat.zero_le N)) (hb N le_rfl) := by
  apply Iso.ext
  let br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r := by
    simpa only [Nat.cast_zero, add_zero] using hb 0 (Nat.zero_le N)
  letI := X.endpointStepToPageAt_epi r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper
  apply (cancel_epi (X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl)).1
  rw [X.endpointStepToPageAt_nativeChain, X.endpointStepToPageAt_stabilized]

/-- Actual original spectral-object coefficient maps commute with the native finite successor composite. -/
@[reassoc]
theorem Hom.nativeSuccessorChainIso_naturality {X Y : SpectralObject C EInt} (φ : X ⟶ Y)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (N : ℕ)
    (bX : ∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ)))
    (bY : ∀ j : ℕ, j ≤ N → PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) (r + (j : ℤ))) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f pq ≫
        (Y.nativeSuccessorChainIso r hr pq N bY).hom =
      (X.nativeSuccessorChainIso r hr pq N bX).hom ≫
        (φ.spectralSequencePageMap skeletalPageCore (r + (N : ℤ)) (by omega)).f pq := by
  rw [X.nativeSuccessorChainIso_eq_stabilizedPageIso, Y.nativeSuccessorChainIso_eq_stabilizedPageIso]
  exact φ.stabilizedPageIso_naturality r (r + (N : ℤ)) hr (by omega) pq
    (pq.1 + pq.2) (-pq.1) rfl rfl
    (by simpa only [Nat.cast_zero, add_zero] using bX 0 (Nat.zero_le N)) (bX N le_rfl)
    (by simpa only [Nat.cast_zero, add_zero] using bY 0 (Nat.zero_le N)) (bY N le_rfl)

/-- Concatenating two actual native successor composites gives the composite over their full interval. -/
theorem nativeSuccessorChainIso_concat (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (N M : ℕ)
    (hb : ∀ j : ℕ, j ≤ N + M → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ))) :
    X.nativeSuccessorChainIso r hr pq N (fun j hj => hb j (by omega)) ≪≫
        X.nativeSuccessorChainIso (r + (N : ℤ)) (by omega) pq M
          (fun j hj => by
            simpa only [Nat.cast_add, add_assoc] using hb (N + j) (by omega)) ≪≫
        (X.skeletalSpectralSequence).pageXIsoOfEq pq
          ((r + (N : ℤ)) + (M : ℤ)) (r + ((N + M : ℕ) : ℤ)) (by omega) (by omega) =
      X.nativeSuccessorChainIso r hr pq (N + M) hb := by
  let bN : ∀ j : ℕ, j ≤ N → PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + (j : ℤ)) :=
    fun j hj => hb j (by omega)
  let bM : ∀ j : ℕ, j ≤ M → PageEndpointBounds X (pq.1 + pq.2) (-pq.1)
      ((r + (N : ℤ)) + (j : ℤ)) := fun j hj => by
    simpa only [Nat.cast_add, add_assoc] using hb (N + j) (by omega)
  let br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r := by
    simpa only [Nat.cast_zero, add_zero] using hb 0 (Nat.zero_le (N + M))
  apply Iso.ext
  letI := X.endpointStepToPageAt_epi r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper
  apply (cancel_epi (X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl)).1
  dsimp only [Iso.trans_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl),
    X.endpointStepToPageAt_nativeChain r hr pq N bN, Category.assoc,
    X.endpointStepToPageAt_nativeChain_assoc (r + (N : ℤ)) (by omega) pq M bM,
    X.endpointStepToPageAt_pageEq, X.endpointStepToPageAt_nativeChain]

end CategoryTheory.Abelian.SpectralObject
