/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TKF91JointIdentifiability

/-! # Tests for the binary model without immigration -/

@[expose] public section

open TKF91 MathlibExt.Probability.LinearBirthDeath

-- Extinction is absorbing: there is no immortal link generating new letters.
example (b d ν p t : ℝ) (s : Bool) : wordProb b d ν p t [] [s] = 0 := by
  simp [wordProb]

-- Both sides of the critical line, with unknown root length and unequal base frequencies.
example : decodeLength (lengthMoments (fun n => sumWords n
    (wordProb 3 1 2 (1 / 4) 2 [false, true]))) = (2, 2, 6) := by
  convert decodeLength_wordProb (b := 3) (d := 1) (t := 2) (by norm_num) (by norm_num)
    (by norm_num) 2 (1 / 4) (x := [false, true]) (by decide) using 1
  norm_num

example : decodeLength (lengthMoments (transitionProb 1 3 2 4)) = (4, 6, 2) := by
  convert decodeLength_lengthMoments (b := 1) (d := 3) (t := 2) (by norm_num) (by norm_num)
    (by norm_num) (M := 4) (by decide) using 1
  norm_num

-- The critical process started at length 3 has second moment 9 + 2·3·2·4 = 57.
example : (lengthMoments (transitionProb 2 2 4 3)).2.1 = 57 := by
  have h := (balanced_lengthMoments (d := 2) (t := 4) (by norm_num) (by norm_num)
    (M := 3) (by decide)).2.1
  norm_num at h ⊢
  exact h

-- A zero shared stem makes the leaf lengths independent even for unequal pendant times.
example (b d u v : ℝ) (i j : ℕ) : pairLengthProb b d 0 u v 1 (i, j) =
    transitionProb b d u 1 i * transitionProb b d v 1 j := by
  simp [pairLengthProb, transitionProb_one_left, prob_zero_time, ite_mul]

-- Changing a single ancestor changes the observed one-letter mass by its unswitched contribution.
example (b d ν p t : ℝ) : founderWordProb b d ν p t false [false] -
    founderWordProb b d ν p t true [false] = (1 - geomRatio b d t) * Real.exp (-(d + ν) * t) := by
  simp [founderWordProb, iidMass]
  ring

-- A nonultrametric cherry with pendant lengths 2 and 3 and no stem above the root.
private def cherry : MetricPhylogeny 2 where
  clades := {{0}, {1}, Finset.univ}
  binary := by
    unfold MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy
    simp [Finset.forall_mem_insert, Finset.exists_mem_insert, Fin.forall_fin_succ] <;> decide
  edge C := if C = {0} then 2 else if C = {1} then 3 else 0
  edge_pos C hC hroot := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | h
    · norm_num
    · norm_num
    · exact (hroot h).elim
  edge_zero C h := by
    rcases h with h | rfl
    · have h₀ : C ≠ {0} := fun e => h (by simp [e])
      have h₁ : C ≠ {1} := fun e => h (by simp [e])
      simp [h₀, h₁]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]

example : cherry.sharedDepth 0 0 = 2 ∧ cherry.sharedDepth 1 1 = 3 ∧
    cherry.sharedDepth 0 1 = 0 := by
  norm_num [MetricPhylogeny.sharedDepth, cherry, Finset.sum_insert,
    show ({0} : Finset (Fin 2)) ≠ {1} by decide,
    show ({0} : Finset (Fin 2)) ≠ Finset.univ by decide,
    show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide]
