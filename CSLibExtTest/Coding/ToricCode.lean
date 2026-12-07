/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ToricCode

open Cslib.CodingTheory
open Cslib.CodingTheory.ToricCode
open scoped Matrix

private abbrev Edge₂ := (ZMod 2 × ZMod 2) × Bool

private def expectedStar : Finset Edge₂ :=
  {((0, 0), false), ((1, 0), false), ((0, 0), true), ((0, 1), true)}

private def expectedPlaquette : Finset Edge₂ :=
  {((0, 0), false), ((0, 1), false), ((0, 0), true), ((1, 0), true)}

-- Independent enumeration of the labels at L = 2: eight edges, four per check, two shared.
example : Fintype.card Edge₂ = 8 ∧ expectedStar.card = 4 ∧ expectedPlaquette.card = 4 ∧
    expectedStar ∩ expectedPlaquette = {((0, 0), false), ((0, 0), true)} := by decide

example : Fintype.card Edge₂ = 8 := card_edge 2

private theorem star_at_origin : ToricCode.star (0 : ZMod 2) 0 = expectedStar := by
  ext e
  rw [mem_star_iff]
  simp only [expectedStar, Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 2) - 1 = 1 by decide]

private theorem plaquette_at_origin : plaquette (0 : ZMod 2) 0 = expectedPlaquette := by
  ext e
  rw [mem_plaquette_iff]
  simp only [expectedPlaquette, Finset.mem_insert, Finset.mem_singleton, zero_add]

-- The actual supports have exactly the independently enumerated sizes and intersection.
example : (ToricCode.star (0 : ZMod 2) 0).card = 4 ∧ (plaquette (0 : ZMod 2) 0).card = 4 ∧
    ToricCode.star (0 : ZMod 2) 0 ∩ plaquette 0 0 = {((0, 0), false), ((0, 0), true)} := by
  rw [star_at_origin, plaquette_at_origin]
  decide

-- The two horizontal edges between (0,0) and (1,0) have indices 0 and 4, not one index.
example : (1 : ZMod 2) + 1 = 0 ∧ (edgeEquiv 2 ((0, 0), false)).val = 0 ∧
    (edgeEquiv 2 ((1, 0), false)).val = 4 ∧ (edgeEquiv 2 ((0, 1), true)).val = 3 := by
  simp only [edgeEquiv_val]
  decide

-- A client uses the general four-edge support lemma at this boundary.
example : (ToricCode.star (0 : ZMod 2) 0).card = 4 ∧ (plaquette (0 : ZMod 2) 0).card = 4 :=
  toric_check_support_card (by decide) 0 0

private def zeroBasis (u : Fin (2 * 2 ^ 2) → ZMod 2) : ℂ := if u = 0 then 1 else 0

-- The all-zero basis state is not fixed by the origin star: the star moves it.
example : toricCode 2 (by decide) ≠ ⊤ := by
  intro htop
  have hv : zeroBasis ∈ toricCode 2 (by decide) := by rw [htop]; exact Submodule.mem_top
  have hmask : (vertexCheck (0 : ZMod 2) 0).x ≠ 0 := by
    intro h
    have hbit := congrFun h (edgeEquiv 2 ((0, 0), false))
    have hmem : ((0, 0), false) ∈ ToricCode.star (0 : ZMod 2) 0 := mem_star_iff.mpr (Or.inl rfl)
    rw [vertexCheck_x_edge, ite_eq_left hmem, Pi.zero_apply] at hbit
    exact one_ne_zero hbit
  have hfix := ((mem_toricCode_iff 2 (by decide) zeroBasis).mp hv).1 0 0
  have h := congrFun hfix 0
  rw [vertexCheck_mulVec_apply, zero_add] at h
  simp [zeroBasis, hmask] at h

-- Enumerate even star–plaquette overlaps in edge coordinates, independently of the numbering.
private theorem face_dot_star (x y s t : ZMod 2) :
    (faceCheck x y).z ⬝ᵥ (vertexCheck s t).x = 0 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (edgeEquiv 2)]
  simp only [faceCheck_z_edge, vertexCheck_x_edge, mem_star_iff, mem_plaquette_iff]
  revert x y s t
  decide

private noncomputable def evenFaceState (u : Fin (2 * 2 ^ 2) → ZMod 2) : ℂ := by
  classical
  exact if ∀ x y : ZMod 2, (faceCheck x y).z ⬝ᵥ u = 0 then 1 else 0

-- The state gives amplitude 1 to bit strings with even parity on every face.
-- A star flip preserves these parities; each face gives phase +1 on this support.
example : evenFaceState ≠ 0 ∧ evenFaceState ∈ toricCode 2 (by decide) := by
  classical
  have hstars (x y : ZMod 2) : (vertexCheck x y).toMatrix *ᵥ evenFaceState = evenFaceState := by
    funext u
    rw [vertexCheck_mulVec_apply]
    have hparity : (∀ s t : ZMod 2, (faceCheck s t).z ⬝ᵥ (u + (vertexCheck x y).x) = 0) ↔
        ∀ s t : ZMod 2, (faceCheck s t).z ⬝ᵥ u = 0 := by
      constructor
      · intro h s t
        have hst := h s t
        rw [dotProduct_add, face_dot_star, add_zero] at hst
        exact hst
      · intro h s t
        rw [dotProduct_add, face_dot_star, add_zero]
        exact h s t
    simp only [evenFaceState, hparity]
  have hfaces (x y : ZMod 2) : (faceCheck x y).toMatrix *ᵥ evenFaceState = evenFaceState := by
    funext u
    rw [faceCheck_mulVec_apply]
    by_cases h : ∀ s t : ZMod 2, (faceCheck s t).z ⬝ᵥ u = 0
    · rw [h x y, CSS.sign_zero, one_mul]
    · simp [evenFaceState, h]
  constructor
  · intro h
    have h₀ := congrFun h 0
    simp [evenFaceState, dotProduct_zero] at h₀
  · exact (mem_toricCode_iff 2 (by decide) evenFaceState).mpr ⟨hstars, hfaces⟩

-- Client: the zero vector satisfies both families of checks, for every allowed L.
example (L : ℕ) (hL : 2 ≤ L) : (0 : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) ∈ toricCode L hL := by
  let _ : NeZero L := ⟨by omega⟩
  apply (mem_toricCode_iff L hL 0).2
  exact ⟨fun _ _ ↦ Matrix.mulVec_zero _, fun _ _ ↦ Matrix.mulVec_zero _⟩
