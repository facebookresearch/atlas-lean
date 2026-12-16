/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.ProteinFamilyPotts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for finite profile and Potts models
-/

open WantedExt.Biology.ProteinFamilyPottsWanted

-- There is exactly one empty sequence, even over an empty alphabet.
example {q : ℕ} (f h : Fin 0 → Fin q → ℝ) (J : Fin 0 → Fin 0 → Fin q → Fin q → ℝ)
    (a : Fin 0 → Fin q) : profileProbability f a = 1 ∧ partitionFunction h J = 1 ∧
      pottsProbability h J a = 1 := by
  simp [profileProbability, partitionFunction, pottsProbability, pottsScore]

-- With zero couplings and log-frequency fields, two sites contribute a product, not a sum.
example {q : ℕ} [NeZero q] (f : Fin 2 → Fin q → ℝ) (hf : ∀ i x, 0 < f i x)
    (hnorm : ∀ i, ∑ x, f i x = 1) (a : Fin 2 → Fin q) :
    pottsProbability (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
      f 0 (a 0) * f 1 (a 1) := by
  obtain ⟨_, _, _, _, _, _, hzero, _⟩ :=
    pottsModel_mutationEffects f hf hnorm (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0)
  simpa [profileProbability, Fin.prod_univ_two] using (hzero a).1

-- With two sites the score uses the upper entry once, without either diagonal or the lower entry.
example (h : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (a : Fin 2 → Fin 2) :
    pottsScore h J a = h 0 (a 0) + h 1 (a 1) + J 0 1 (a 0) (a 1) := by
  simp [pottsScore, Finset.sum_filter, Fin.sum_univ_two]

-- Changing either endpoint changes the corresponding argument of the same upper entry.
example (h : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (a : Fin 2 → Fin 2)
    (b : Fin 2) :
    (Real.log (pottsProbability h J (Function.update a 0 b)) - Real.log (pottsProbability h J a) =
      h 0 b - h 0 (a 0) + (J 0 1 b (a 1) - J 0 1 (a 0) (a 1))) ∧
    (Real.log (pottsProbability h J (Function.update a 1 b)) - Real.log (pottsProbability h J a) =
      h 1 b - h 1 (a 1) + (J 0 1 (a 0) b - J 0 1 (a 0) (a 1))) := by
  obtain ⟨_, _, _, _, _, _, _, hsub, _, _⟩ := pottsModel_mutationEffects (fun _ _ => 1 / 2)
    (by intros; norm_num) (by intro; norm_num [Fin.sum_univ_two]) h J
  constructor
  · simpa [Finset.sum_filter, Fin.sum_univ_two, coupling] using hsub a 0 b
  · simpa [Finset.sum_filter, Fin.sum_univ_two, coupling] using hsub a 1 b
