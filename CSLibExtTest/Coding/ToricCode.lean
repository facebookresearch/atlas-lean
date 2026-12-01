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

-- If every state were in the code, both origin checks would act as the identity, hence
-- agree. Their Pauli labels differ on the horizontal edge leaving the origin.
example : toricCode 2 (by decide) ≠ ⊤ := by
  intro htop
  let e := Fintype.equivFinOfCardEq (toric_edge_card 2)
  let A : PauliGroup (2 * 2 ^ 2) := ⟨0, fun i ↦ if e.symm i ∈ star₀ then 1 else 0, 0⟩
  let B : PauliGroup (2 * 2 ^ 2) := ⟨0, 0, fun i ↦ if e.symm i ∈ face₀ then 1 else 0⟩
  have hlin : A.toMatrix.toLin' = B.toMatrix.toLin' := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ toricCode 2 (by decide) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨hs, hp⟩ := (mem_toricCode_iff 2 (by decide) v).mp hv
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact (hs 0 0).trans (hp 0 0).symm
  have hAB : A = B := PauliGroup.toMatrix_injective (Matrix.toLin'.injective hlin)
  have h := congrArg (fun a : PauliGroup (2 * 2 ^ 2) ↦ a.x (e ((0, 0), false))) hAB
  have hmem : ((0, 0), false) ∈ star₀ := by decide
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
    (by simpa only [A, B, Equiv.symm_apply_apply, hmem, ite_true, Pi.zero_apply] using h)

-- Client: the zero vector satisfies both families of checks, for every allowed L.
example (L : ℕ) (hL : 2 ≤ L) : (0 : (Fin (2 * L ^ 2) → ZMod 2) → ℂ) ∈ toricCode L hL := by
  apply (mem_toricCode_iff L hL 0).2
  exact ⟨fun _ _ ↦ Matrix.mulVec_zero _, fun _ _ ↦ Matrix.mulVec_zero _⟩
