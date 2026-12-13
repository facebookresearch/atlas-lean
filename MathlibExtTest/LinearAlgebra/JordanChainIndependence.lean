/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.JordanChainIndependence
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fin.VecNotation

/-! # Tests for independence of Jordan chains -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- One preimage of a nonzero kernel vector gives an independent pair.
example (T : Module.End K V) (x y : V) (hx : x ≠ 0) (h₀ : T x = 0) (hy : T y = x) :
    LinearIndependent K ![x, y] := by
  let v : (Σ _ : Unit, Fin 2) → V := fun p ↦ ![x, y] p.2
  have h := T.linearIndependent_of_jordanChains (d := fun _ : Unit ↦ 1) v
    (fun _ ↦ h₀) (fun _ j ↦ by rw [Subsingleton.elim j 0]; exact hy)
    (linearIndependent_unique_iff.mpr hx)
  exact h.comp (fun j : Fin 2 ↦ ⟨(), j⟩) (fun _ _ e ↦ congrArg Sigma.snd e)

-- No vector can occur in two different chains, irrespective of their lengths or positions.
example {ι : Type*} (T : Module.End K V) {d : ι → ℕ} (v : (Σ i, Fin (d i + 1)) → V)
    (h₀ : ∀ i, T (v ⟨i, 0⟩) = 0)
    (hs : ∀ i (j : Fin (d i)), T (v ⟨i, j.succ⟩) = v ⟨i, j.castSucc⟩)
    (hb : LinearIndependent K (fun i ↦ v ⟨i, 0⟩)) {i i' : ι} (hi : i ≠ i')
    (j : Fin (d i + 1)) (j' : Fin (d i' + 1)) : v ⟨i, j⟩ ≠ v ⟨i', j'⟩ := by
  intro h
  exact hi (congrArg Sigma.fst ((T.linearIndependent_of_jordanChains v h₀ hs hb).injective h))
