/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PerTokenPerplexity

/-!
# Tests for per-token perplexity on held-out text

This module exercises `Cslib.MachineLearning.InformationTheory.perTokenPerplexity_spec`
on concrete vocabularies, models and corpora, covering streams and sentences, empty and
nonempty samples, finite and infinite scores, and the likelihood formula.
-/

namespace CSLibExtTest.ComputerScience.PerTokenPerplexity

open Cslib.MachineLearning.InformationTheory
open scoped ENNReal BigOperators

private noncomputable def uniformBool : PMF Bool :=
  PMF.ofFintype (fun _ => (1/2 : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, div_eq_mul_inv, one_mul]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

example : (heldOutTokenSample false (.inl [true, false])).length = 2 := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inl [true, false])
  exact h.1

example : (heldOutTokenSample false
    (.inr [[⟨true, by simp⟩], [⟨true, by simp⟩, ⟨true, by simp⟩]])).length = 5 := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inr [[⟨true, by simp⟩], [⟨true, by simp⟩, ⟨true, by simp⟩]])
  exact h.1

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false (.inl []) = none := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false (.inl [])
  exact (h.2.1).mpr h.1

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false (.inr []) = none := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false (.inr [])
  exact (h.2.1).mpr h.1

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false
    (.inl [true, false]) ≠ none := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inl [true, false])
  have hN : (heldOutTokenSample false (.inl [true, false])).length ≠ 0 := by decide
  exact mt (h.2.1).mp hN

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false
    (.inl [true, false]) =
    some (baseTwoPerplexity (crossEntropyLoss (fun _ : List Bool => uniformBool)
      (heldOutTokenSample false (.inl [true, false])).get)) := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inl [true, false])
  have hN : (heldOutTokenSample false (.inl [true, false])).length ≠ 0 := by decide
  exact (h.2.2 hN).1

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false
    (.inl [true, false]) ≠ some ∞ := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inl [true, false])
  have hN : (heldOutTokenSample false (.inl [true, false])).length ≠ 0 := by decide
  have hInf := (h.2.2 hN).2.1
  have hpos : ∀ i : Fin (heldOutTokenSample false (.inl [true, false])).length,
      (fun _ : List Bool => uniformBool)
        ((heldOutTokenSample false (.inl [true, false])).get i).1
        ((heldOutTokenSample false (.inl [true, false])).get i).2 ≠ 0 := by
    intro i
    simp [uniformBool]
  have hHne : crossEntropyLoss (fun _ : List Bool => uniformBool)
      (heldOutTokenSample false (.inl [true, false])).get ≠ ∞ := by
    intro htop
    rw [crossEntropyLoss_eq_top_iff _ _ hN] at htop
    obtain ⟨i, hi⟩ := htop
    exact hpos i hi
  exact mt hInf.mp hHne

example : perTokenPerplexity (fun _ : List Bool => PMF.pure true) false
    (.inl [true, false]) = some ∞ := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => PMF.pure true) false
    (.inl [true, false])
  have hN : (heldOutTokenSample false (.inl [true, false])).length ≠ 0 := by decide
  have hZero := (h.2.2 hN).2.2.2
  apply hZero.mpr
  refine ⟨⟨1, by decide⟩, ?_⟩
  change (PMF.pure true) false = 0
  simp

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false
    (.inl [true, false]) =
    some ((∏ i : Fin (heldOutTokenSample false (.inl [true, false])).length,
      (fun _ : List Bool => uniformBool)
        ((heldOutTokenSample false (.inl [true, false])).get i).1
        ((heldOutTokenSample false (.inl [true, false])).get i).2) ^
      (-1 / ((heldOutTokenSample false (.inl [true, false])).length : ℝ))) := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inl [true, false])
  have hN : (heldOutTokenSample false (.inl [true, false])).length ≠ 0 := by decide
  have hne : ∀ i : Fin (heldOutTokenSample false (.inl [true, false])).length,
      (fun _ : List Bool => uniformBool)
        ((heldOutTokenSample false (.inl [true, false])).get i).1
        ((heldOutTokenSample false (.inl [true, false])).get i).2 ≠ 0 := by
    intro i
    simp [uniformBool]
  have hLne0 : (∏ i : Fin (heldOutTokenSample false (.inl [true, false])).length,
      (fun _ : List Bool => uniformBool)
        ((heldOutTokenSample false (.inl [true, false])).get i).1
        ((heldOutTokenSample false (.inl [true, false])).get i).2) ≠ 0 := by
    intro h0
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact hne i hi
  have hL : 0 < ∏ i : Fin (heldOutTokenSample false (.inl [true, false])).length,
      (fun _ : List Bool => uniformBool)
        ((heldOutTokenSample false (.inl [true, false])).get i).1
        ((heldOutTokenSample false (.inl [true, false])).get i).2 :=
    pos_iff_ne_zero.mpr hLne0
  exact (h.2.2 hN).2.2.1 hL

example : perTokenPerplexity (fun _ : List Bool => uniformBool) false
    (.inr [[⟨true, by simp⟩], [⟨true, by simp⟩, ⟨true, by simp⟩]]) ≠ none := by
  have h := perTokenPerplexity_spec (fun _ : List Bool => uniformBool) false
    (.inr [[⟨true, by simp⟩], [⟨true, by simp⟩, ⟨true, by simp⟩]])
  have hN : (heldOutTokenSample false
      (.inr [[⟨true, by simp⟩], [⟨true, by simp⟩, ⟨true, by simp⟩]])).length ≠ 0 := by decide
  exact mt (h.2.1).mp hN

end CSLibExtTest.ComputerScience.PerTokenPerplexity
