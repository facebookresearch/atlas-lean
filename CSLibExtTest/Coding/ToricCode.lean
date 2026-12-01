/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ToricCode

open Cslib.CodingTheory
open scoped Matrix

private abbrev Edge₂ := (ZMod 2 × ZMod 2) × Bool

private def star₀ : Finset Edge₂ :=
  {((0, 0), false), ((0 - 1, 0), false), ((0, 0), true), ((0, 0 - 1), true)}

private def face₀ : Finset Edge₂ :=
  {((0, 0), false), ((0, 0 + 1), false), ((0, 0), true), ((0 + 1, 0), true)}

-- At L = 2, the incoming edge at the origin wraps from coordinate 1, not coordinate 0.
example : star₀ = {((0, 0), false), ((1, 0), false), ((0, 0), true), ((0, 1), true)} := by
  decide

example : face₀ = {((0, 0), false), ((0, 1), false), ((0, 0), true), ((1, 0), true)} := by
  decide

-- Independent enumeration: there are eight qubits, four edges in each check, and the
-- two checks based at the origin share precisely the outgoing horizontal and vertical edges.
example : Fintype.card Edge₂ = 8 ∧ star₀.card = 4 ∧ face₀.card = 4 ∧
    star₀ ∩ face₀ = {((0, 0), false), ((0, 0), true)} := by
  decide

-- The edge starting at x = 1 returns to x = 0, but differs from the edge starting at x = 0.
example : (1 : ZMod 2) + 1 = 0 ∧ (((1, 0), false) : Edge₂) ≠ ((0, 0), false) := by
  decide

-- The public support result applies at this boundary as well.
example : star₀.card = 4 ∧ face₀.card = 4 :=
  toric_check_support_card (L := 2) (by decide) 0 0

private noncomputable def edgeIndex : Edge₂ ≃ Fin (2 * 2 ^ 2) :=
  Fintype.equivFinOfCardEq (toric_edge_card 2)

private noncomputable def starMask (x y : ZMod 2) (i : Fin (2 * 2 ^ 2)) : ZMod 2 :=
  if edgeIndex.symm i ∈
      ({((x, y), false), ((x - 1, y), false), ((x, y), true), ((x, y - 1), true)} : Finset Edge₂)
    then 1 else 0

private noncomputable def faceMask (x y : ZMod 2) (i : Fin (2 * 2 ^ 2)) : ZMod 2 :=
  if edgeIndex.symm i ∈
      ({((x, y), false), ((x, y + 1), false), ((x, y), true), ((x + 1, y), true)} : Finset Edge₂)
    then 1 else 0

private def zeroBasis (u : Fin (2 * 2 ^ 2) → ZMod 2) : ℂ := if u = 0 then 1 else 0

-- The all-zero basis state is not fixed by the origin star: the star moves it.
example : toricCode 2 (by decide) ≠ ⊤ := by
  intro htop
  have hv : zeroBasis ∈ toricCode 2 (by decide) := by rw [htop]; exact Submodule.mem_top
  have hfix : CSS.pauli (starMask 0 0) 0 *ᵥ zeroBasis = zeroBasis :=
    ((mem_toricCode_iff 2 (by decide) zeroBasis).mp hv).1 0 0
  have hmask : starMask 0 0 ≠ 0 := by
    intro h
    have hbit := congrFun h (edgeIndex ((0, 0), false))
    have hmem : ((0, 0), false) ∈ star₀ := by decide
    simp only [starMask, Equiv.symm_apply_apply, Pi.zero_apply] at hbit
    change (if ((0, 0), false) ∈ star₀ then 1 else 0) = (0 : ZMod 2) at hbit
    rw [ite_eq_left hmem] at hbit
    exact one_ne_zero hbit
  have h := congrFun hfix 0
  rw [CSS.pauli_mulVec_apply, zero_dotProduct, CSS.sign_zero, one_mul, zero_add] at h
  simp [zeroBasis, hmask] at h

-- Every star meets every face in an even number of edges. Enumerate the four vertices
-- and four faces on the labelled lattice, without evaluating the arbitrary edge numbering.
private theorem faceMask_dot_starMask (x y s t : ZMod 2) :
    faceMask x y ⬝ᵥ starMask s t = 0 := by
  unfold dotProduct
  rw [← Equiv.sum_comp edgeIndex]
  simp only [faceMask, starMask, Equiv.symm_apply_apply]
  revert x y s t
  decide

private noncomputable def evenFaceState (u : Fin (2 * 2 ^ 2) → ZMod 2) : ℂ := by
  classical
  exact if ∀ x y, faceMask x y ⬝ᵥ u = 0 then 1 else 0

-- The state gives amplitude 1 to bit strings with even parity on every face.
-- A star flip preserves these parities; each face gives phase +1 on this support.
example : evenFaceState ≠ 0 ∧ evenFaceState ∈ toricCode 2 (by decide) := by
  classical
  have hstars (x y : ZMod 2) : CSS.pauli (starMask x y) 0 *ᵥ evenFaceState = evenFaceState := by
    funext u
    rw [CSS.pauli_mulVec_apply, zero_dotProduct, CSS.sign_zero, one_mul]
    have hparity : (∀ s t, faceMask s t ⬝ᵥ (u + starMask x y) = 0) ↔
        ∀ s t, faceMask s t ⬝ᵥ u = 0 := by
      constructor
      · intro h s t
        have hst := h s t
        rw [dotProduct_add, faceMask_dot_starMask, add_zero] at hst
        exact hst
      · intro h s t
        rw [dotProduct_add, faceMask_dot_starMask, add_zero]
        exact h s t
    simp only [evenFaceState, hparity]
  have hfaces (x y : ZMod 2) : CSS.pauli 0 (faceMask x y) *ᵥ evenFaceState = evenFaceState := by
    funext u
    rw [CSS.pauli_mulVec_apply, add_zero]
    by_cases h : ∀ s t, faceMask s t ⬝ᵥ u = 0
    · rw [h x y, CSS.sign_zero, one_mul]
    · simp [evenFaceState, h]
  constructor
  · intro h
    have h₀ := congrFun h 0
    simp [evenFaceState, dotProduct_zero] at h₀
  · exact (mem_toricCode_iff 2 (by decide) evenFaceState).mpr ⟨hstars, hfaces⟩

-- Client: the zero vector satisfies both families of checks, for every allowed L.
example (L : ℕ) (hL : 2 ≤ L) : (0 : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) ∈ toricCode L hL := by
  apply (mem_toricCode_iff L hL 0).2
  exact ⟨fun _ _ ↦ Matrix.mulVec_zero _, fun _ _ ↦ Matrix.mulVec_zero _⟩
