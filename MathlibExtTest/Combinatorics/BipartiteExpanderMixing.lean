/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BipartiteExpanderMixing
import Mathlib.Logic.Equiv.Fin.Rotate

open Finset Fintype Real MathlibExt.Combinatorics
open scoped BigOperators

namespace MathlibExtTest.BipartiteDarts

-- Coordinate swap realizes the complete bipartite graph. Its walk is the averaging map,
-- which annihilates every mean-zero vector, so the discrepancy vanishes identically.
private theorem sigma_complete (d : ℕ) : BipartiteDarts.sigma (Equiv.prodComm (Fin d) (Fin d)) = 0 := by
  let A := {c : ℝ | 0 ≤ c ∧ ∀ f : Fin d → ℝ, (𝔼 y, f y) = 0 →
    (𝔼 _x : Fin d, (𝔼 i : Fin d, f i) ^ 2) ≤ c ^ 2 * (𝔼 y, f y ^ 2)}
  have h0 : (0 : ℝ) ∈ A := ⟨le_rfl, fun f hf => by simp [hf]⟩
  change sInf A = 0
  exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ h0) (le_csInf ⟨0, h0⟩ (fun _ h => h.1))

example (D : ℕ) (hD : 1 ≤ D) (U T : Finset (Fin D)) :
    (Nat.card {p : Fin D × Fin D // p.1 ∈ U ∧ p.2 ∈ T} : ℝ) =
      D * (U.card : ℝ) * T.card / Fintype.card (Fin D) := by
  have h := (BipartiteDarts.expander_mixing hD (Equiv.prodComm (Fin D) (Fin D))).2 U T
  dsimp only at h
  rw [sigma_complete] at h
  simpa [Equiv.prodComm, sub_eq_zero] using h

-- The incidence matrix need not be symmetric: each left vertex goes to its successor on
-- the right by two parallel edges. The reverse pair has no edges.
private def directedCycle := (finRotate 3).prodCongr (Equiv.refl (Fin 2))

example : (univ.filter fun p : Fin 3 × Fin 2 => p.1 = 0 ∧ (directedCycle p).1 = 1).card = 2 ∧
    (univ.filter fun p : Fin 3 × Fin 2 => p.1 = 1 ∧ (directedCycle p).1 = 0).card = 0 := by decide

example : |(2 : ℝ) - 2 / 3| ≤ BipartiteDarts.sigma directedCycle * 2 := by
  have h := (BipartiteDarts.expander_mixing (D := 2) (by decide) directedCycle).2 {0} {1}
  have hc : Nat.card {p : Fin 3 × Fin 2 // p.1 ∈ ({0} : Finset (Fin 3)) ∧
      (directedCycle p).1 ∈ ({1} : Finset (Fin 3))} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  dsimp only at h
  rw [hc] at h
  simpa only [Nat.cast_ofNat, Finset.card_singleton, Nat.cast_one, mul_one, Fintype.card_fin,
    Real.sqrt_one] using h

-- In a double cover the factor multiplying the square root is exactly D times the
-- original walk parameter, not D times the spectral parameter of the full bipartite graph.
open Classical in
example {V : Type*} [Fintype V] (D : ℕ+) (G : RotationMap V (Fin D)) (U T : Finset V) :
    let e := Nat.card {p : V × Fin D // p.1 ∈ U ∧ (G.rot p).1 ∈ T}
    |(e : ℝ) - D.val * (U.card : ℝ) * T.card / card V| ≤
      G.walkLambda * D.val * √(U.card * (T.card : ℝ)) := by
  have h := (BipartiteDarts.expander_mixing D.property
    (Function.Involutive.toPerm G.rot G.rot_rot)).2 U T
  dsimp only
  rw [← BipartiteDarts.sigma_doubleCover D G]
  exact h

end MathlibExtTest.BipartiteDarts
