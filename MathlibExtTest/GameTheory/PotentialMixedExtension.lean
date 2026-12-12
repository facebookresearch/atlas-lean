/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.MixedPayoffComputations
import MathlibExt.GameTheory.PotentialMixedExtension

/-! # Tests for potentials of a finite game and of its mixed extension

* a two-player game with a weighted potential for the weights `1` and `2`, whose costs are not
  the weighted potential itself: each also depends on the other player's strategy; the theorem
  makes the multilinear extension of the potential a weighted potential of the mixed extension;
* the multilinear extension agrees with the potential at the profiles of point masses;
* matching pennies has no weighted potential for any weights, and no exact potential, so by the
  theorem its mixed extension has none either, although it has a continuum of mixed profiles;
* weights that are not all positive admit no weighted potential.
-/

namespace MathlibExtTest.GameTheory.PotentialMixedExtension

open Convexity MathlibExt.GameTheory.MixedNashExistence MathlibExt.GameTheory.PotentialGame
open Function

/-! ## A game with a weighted potential -/

/-- The potential, in integers: `1` if the two players' strategies match, `0` otherwise. -/
def potW : (Fin 2 → Fin 2) → ℤ := fun s => if s 0 = s 1 then 1 else 0

/-- The weights `1` and `2`, in integers. -/
def wtsW : Fin 2 → ℤ := ![1, 2]

/-- The costs, in integers: player `i` pays `wtsW i * potW s` plus a term in the other player's
strategy only. -/
def costW : Fin 2 → (Fin 2 → Fin 2) → ℤ := fun i s =>
  if i = 0 then potW s + (s 1 : ℤ) else 2 * potW s + 3 * (s 0 : ℤ)

-- The weighted-potential identity, checked on all profiles, players and deviations.
theorem costW_identity : ∀ (s : Fin 2 → Fin 2) (i a : Fin 2),
    costW i (update s i a) - costW i s = wtsW i * (potW (update s i a) - potW s) := by
  decide +kernel

theorem costW_isWeightedPotential :
    IsWeightedPotential (fun i s => (costW i s : ℝ)) (fun s => (potW s : ℝ))
      (fun i => (wtsW i : ℝ)) := by
  refine ⟨fun i => ?_, fun s i a => ?_⟩
  · have h : 0 < wtsW i := by revert i; decide
    dsimp only
    exact_mod_cast h
  · dsimp only
    exact_mod_cast costW_identity s i a

-- The costs are not the weighted potential: player `0`'s cost changes with player `1`'s
-- strategy at the same value of the potential.
example : costW 0 ![0, 0] ≠ costW 0 ![1, 1] ∧ potW ![0, 0] = potW ![1, 1] := by decide

-- The theorem: the multilinear extension is a weighted potential of the mixed extension.
example : IsWeightedPotential
    (fun i (σ : Fin 2 → StdSimplex ℝ (Fin 2)) => expectedPayoff (fun i s => (costW i s : ℝ)) σ i)
    (fun σ => ∑ s, (∏ j, (σ j).weights (s j)) * (potW s : ℝ)) (fun i => (wtsW i : ℝ)) :=
  (exists_potential_iff_mixedExtension _ _).2.1 _ costW_isWeightedPotential

-- At the profile of point masses at `t`, the multilinear extension takes the value `potW t`.
example (t : Fin 2 → Fin 2) :
    ∑ s, (∏ j, (StdSimplex.single (R := ℝ) (t j)).weights (s j)) * (potW s : ℝ) = potW t :=
  expectedPayoff_single (fun _ s => (potW s : ℝ)) t 0

/-! ## Matching pennies -/

/-- Matching pennies in cost form: player `0` pays `1` on a mismatch, player `1` on a match. -/
noncomputable def costMP : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun i s =>
  if i = 0 then (if s 0 = s 1 then 0 else 1) else (if s 0 = s 1 then 1 else 0)

/-- Around the cycle `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)` each deviation raises the
deviator's cost by `1`, so no positive weights can turn these increases into the changes of one
function, which add up to `0` around a cycle. -/
theorem costMP_not_isWeightedPotential (Φ : (Fin 2 → Fin 2) → ℝ) (w : Fin 2 → ℝ) :
    ¬ IsWeightedPotential costMP Φ w := by
  intro h
  have e₁ := h.2 ![0, 0] 0 1
  have e₂ := h.2 ![1, 0] 1 1
  have e₃ := h.2 ![1, 1] 0 0
  have e₄ := h.2 ![0, 1] 1 0
  rw [show update ![0, 0] 0 (1 : Fin 2) = ![1, 0] by decide] at e₁
  rw [show update ![1, 0] 1 (1 : Fin 2) = ![1, 1] by decide] at e₂
  rw [show update ![1, 1] 0 (0 : Fin 2) = ![0, 1] by decide] at e₃
  rw [show update ![0, 1] 1 (0 : Fin 2) = ![0, 0] by decide] at e₄
  simp only [costMP, Fin.isValue, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, sub_zero,
    zero_ne_one] at e₁ e₂ e₃ e₄
  have p₁ := (pos_iff_pos_of_mul_pos (by linarith : 0 < w 0 * (Φ ![1, 0] - Φ ![0, 0]))).mp (h.1 0)
  have p₂ := (pos_iff_pos_of_mul_pos (by linarith : 0 < w 1 * (Φ ![1, 1] - Φ ![1, 0]))).mp (h.1 1)
  have p₃ := (pos_iff_pos_of_mul_pos (by linarith : 0 < w 0 * (Φ ![0, 1] - Φ ![1, 1]))).mp (h.1 0)
  have p₄ := (pos_iff_pos_of_mul_pos (by linarith : 0 < w 1 * (Φ ![0, 0] - Φ ![0, 1]))).mp (h.1 1)
  linarith

-- Hence the mixed extension of matching pennies has no weighted potential, for any weights.
example (w : Fin 2 → ℝ) : ¬ ∃ Ψ : (Fin 2 → StdSimplex ℝ (Fin 2)) → ℝ,
    IsWeightedPotential (fun i (σ : Fin 2 → StdSimplex ℝ (Fin 2)) => expectedPayoff costMP σ i)
      Ψ w := fun hΨ =>
  let ⟨Φ, hΦ⟩ := (exists_potential_iff_mixedExtension costMP w).1.2 hΨ
  costMP_not_isWeightedPotential Φ w hΦ

-- Nor an exact potential.
example : ¬ ∃ Ψ : (Fin 2 → StdSimplex ℝ (Fin 2)) → ℝ,
    IsExactPotential (fun i (σ : Fin 2 → StdSimplex ℝ (Fin 2)) => expectedPayoff costMP σ i) Ψ :=
  fun hΨ =>
    let ⟨Φ, hΦ⟩ := (exists_potential_iff_mixedExtension costMP 1).2.2.1.2 hΨ
    costMP_not_isWeightedPotential Φ _ (isWeightedPotential_one_iff_isExactPotential.mpr hΦ)

/-! ## Weights must be positive -/

-- With a zero weight there is no weighted potential, of any game or of its mixed extension.
example (c : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Ψ : (Fin 2 → StdSimplex ℝ (Fin 2)) → ℝ) :
    ¬ IsWeightedPotential (fun i (σ : Fin 2 → StdSimplex ℝ (Fin 2)) => expectedPayoff c σ i) Ψ
      ![1, 0] :=
  fun h => by simpa using h.1 1

end MathlibExtTest.GameTheory.PotentialMixedExtension
