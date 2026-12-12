/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.FractionalIsomorphism
import Mathlib.Tactic.FinCases

open SimpleGraph Finset Matrix
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

private abbrev prism := fromRel (fun x y : Fin 6 => x.val / 3 = y.val / 3 ∨ x.val % 3 = y.val % 3)
private abbrev bip := fromRel (fun x y : Fin 6 => x < 3 ∧ 3 ≤ y)
private abbrev blank {n : ℕ} (_ : Fin n) := false
private abbrev marked {n : ℕ} (x : Fin n) := decide (x.val = 0)
private abbrev color₁ := Bool × Multiset Bool
private abbrev color₂ := color₁ × Multiset color₁
private instance : DecidableEq (WLColor Bool 1) := inferInstanceAs (DecidableEq color₁)
private instance : DecidableEq (WLColor Bool 2) := inferInstanceAs (DecidableEq color₂)

-- The constant rational matrix is an actual witness between two nonisomorphic
-- connected cubic graphs. There is no triangle in K₃,₃, but 012 is one in the prism.
private lemma uniform : prism.IsFractionalIsomorphism bip blank blank
    (Matrix.of (fun _ _ : Fin 6 => (1 / 6 : ℚ))) := by
  have row : (∑ _ : Fin 6, (1 / 6 : ℚ)) = 1 := by decide +kernel
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => by change (0 : ℚ) ≤ 1 / 6; decide +kernel,
    fun _ => row, fun _ => row⟩, ?_, fun _ _ _ => rfl⟩
  ext i j
  exact (by decide +kernel : ∀ i j, (prism.adjMatrix ℚ * of (fun _ _ : Fin 6 => (1 / 6 : ℚ))) i j =
    (of (fun _ _ : Fin 6 => (1 / 6 : ℚ)) * bip.adjMatrix ℚ) i j) i j

example : (∀ k, wlColors prism blank k = wlColors bip blank k) ∧ ¬Nonempty (prism ≃g bip) := by
  constructor
  · intro k
    have late := (exists_fractionalIsomorphism_iff_wlColors (G := prism) (H := bip) ℚ blank blank
      (le_max_left (Fintype.card (Fin 6) - 1) k)).mp ⟨_, uniform⟩
    exact wlColors_eq_of_le prism bip blank blank (le_max_right _ _) late
  · rintro ⟨e⟩
    have impossible := (by decide +kernel : ∀ a b c, bip.Adj a b → bip.Adj b c → ¬bip.Adj a c)
      (e 0) (e 1) (e 2)
    exact impossible (e.toHom.map_adj (show prism.Adj 0 1 by decide))
      (e.toHom.map_adj (show prism.Adj 1 2 by decide))
      (e.toHom.map_adj (show prism.Adj 0 2 by decide))

-- Mark vertex 0 in each graph. Round 1 still agrees, but round 2 sees the
-- triangle through the marked prism vertex. No real witness respects the mark.
example : wlColors prism marked 1 = wlColors bip marked 1 ∧
    wlColors prism marked 2 ≠ wlColors bip marked 2 ∧
    ¬∃ X : Matrix (Fin 6) (Fin 6) ℝ, prism.IsFractionalIsomorphism bip marked marked X := by
  have first : wlColors prism marked 1 = wlColors bip marked 1 := by decide +kernel
  have mismatch : (wlColors prism marked 2 : Multiset color₂) ≠ wlColors bip marked 2 := by
    decide +kernel
  refine ⟨first, mismatch, ?_⟩
  rintro ⟨X, iso⟩
  have five := (exists_fractionalIsomorphism_iff_wlColors (G := prism) (H := bip) ℝ marked marked
    (by decide : Fintype.card (Fin 6) - 1 ≤ 5)).mp ⟨X, iso⟩
  exact mismatch (wlColors_eq_of_le prism bip marked marked (by decide : 2 ≤ 5) five)

-- In the two differently labeled stars, the center must match the center. Every
-- leaf may match any leaf. The uniform witness has entries 1, 1 / 3, or 0.
private abbrev claw (c : Fin 4) := fromRel (fun x _ : Fin 4 => x = c)
private abbrev center (c x : Fin 4) := decide (x = c)
example : let X := Matrix.of (fun i j : Fin 4 =>
      if center 0 i = center 2 j then (if i = 0 then 1 else 1 / 3 : ℚ) else 0)
    (claw 0).IsFractionalIsomorphism (claw 2) blank blank X ∧
      X 0 2 = 1 ∧ X 1 0 = 1 / 3 ∧ X 0 1 = 0 := by
  dsimp only
  have comm : IsCommonEquitableColoring (claw 0) (claw 2) blank blank (center 0) (center 2) := by
    unfold IsCommonEquitableColoring; decide +kernel
  have h := fractionalIsomorphism_of_commonEquitable (K := ℚ) comm
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  convert h using 1
  congr 1; ext i j; revert i j; decide +kernel

-- Mark the first endpoint of a four-vertex path. One round already distinguishes
-- every vertex; the only allowable self-witness is the identity, even over ℝ.
private abbrev path := fromRel (fun i j : Fin 4 => i.val + 1 = j.val)
example (X : Matrix (Fin 4) (Fin 4) ℝ) (h : path.IsFractionalIsomorphism path marked marked X) :
    X = 1 := by
  have discrete : Function.Injective (wlColor path marked 1 : Fin 4 → color₁) := by decide +kernel
  obtain ⟨e, _, perm⟩ := h.exists_iso_of_injective_wlColor discrete
  have fix (i) : i = e i := discrete (h.wlColor_eq 1 i (e i) (by rw [perm]; simp))
  ext i j; rw [perm, ← fix i, Matrix.one_apply]

-- On an empty graph with two indistinguishable vertices, witnesses form a whole
-- interval. At t=1 the support is diagonal; the rational witness t=1/2 has full support.
example (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : (⊥ : SimpleGraph (Fin 2)).IsFractionalIsomorphism
    ⊥ blank blank !![t, 1-t; 1-t, t] := by
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩, ?_, fun _ _ _ => rfl⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [lo, hi]
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two]
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  · simp

-- Zero vertices: the unit-row and unit-column conditions have no instances to
-- satisfy; there is a rational maximum-support witness already at round zero.
example : ∃ X : Matrix (Fin 0) (Fin 0) ℚ, (⊥ : SimpleGraph (Fin 0)).IsFractionalIsomorphism
    ⊥ blank blank X := by
  obtain ⟨X, valid, _⟩ := exists_max_support_fractionalIsomorphism (G := (⊥ : SimpleGraph (Fin 0)))
    (H := ⊥) blank blank (k := 0) (by decide) rfl
  exact ⟨X, valid⟩
