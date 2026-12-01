/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs

open MetaMathlibExt PowerSeries

-- With no allowed part, only the empty tuple remains.
private theorem emptyAlphabet : arndtGF (fun _ => False) = 1 := by
  have h := arndtGF_mul_one_sub_pairs (fun _ => False) id
  simpa [show (mk fun _ ↦ (0 : Polynomial ℤ)) = 0 by ext; simp] using h

-- A single allowed part gives a linear series, not arbitrary repetitions of that part.
private theorem singletonAlphabet : arndtGF (fun i => i = 1) = 1 + C Polynomial.X * X := by
  have h := arndtGF_mul_one_sub_pairs (fun i => i = 1) (by decide)
  have hpair (n : ℕ) : (((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
      ij.2 < ij.1 ∧ ij.1 = 1 ∧ ij.2 = 1 ∧ ij.1 + ij.2 = n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_, hlt, ha, hb, _⟩ := Finset.mem_filter.mp hp
    omega
  have hX : (mk fun i ↦ if i = 1 then (1 : Polynomial ℤ) else 0) = X := by
    apply PowerSeries.ext
    simp [coeff_X]
  simpa [hpair, hX, show (mk fun _ ↦ (0 : Polynomial ℤ)) = 0 by ext; simp] using h

-- The sparse set admits (3,1) and its paired repetitions, despite excluding the weight 4.
private theorem sparseAlphabet : arndtCompositionCount (fun i => i = 1 ∨ i = 3) 4 1 = 0 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 4 2 = 1 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 5 3 = 1 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 8 4 = 1 := by decide

-- Counts alone cannot distinguish (3,1) from its reversal. Check the actual pair fiber.
private theorem sparsePair : (((Finset.range 4) ×ˢ (Finset.range 4)).filter fun ij =>
    ij.2 < ij.1 ∧ (ij.1 = 1 ∨ ij.1 = 3) ∧ (ij.2 = 1 ∨ ij.2 = 3) ∧ ij.1 + ij.2 = 4) =
      {(3, 1)} := by decide

-- At weight five, (4,1) and (3,2) both contribute to y², but neither is a singleton.
private theorem boundedCounts : arndtCompositionCount (fun i => 0 < i ∧ i ≤ 4) 5 2 = 2 ∧
    arndtCompositionCount (fun i => 0 < i ∧ i ≤ 4) 5 1 = 0 := by decide

-- Both descending pairs give separate length-two terms. There are also two length-three
-- tuples of the same weight, so the entire weight coefficient is not just a pair count.
private theorem boundedWeightFive : PowerSeries.coeff 5 (arndtGF (fun i => 0 < i ∧ i ≤ 4)) =
    2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  let S := fun i : ℕ => 0 < i ∧ i ≤ 4
  change PowerSeries.coeff 5 (arndtGF S) = _
  have h0 : arndtCompositionCount S 5 0 = 0 := by decide
  have h1 : arndtCompositionCount S 5 1 = 0 := by decide
  have h2 : arndtCompositionCount S 5 2 = 2 := by decide
  have h3 : arndtCompositionCount S 5 3 = 2 := by decide
  have h4 : arndtCompositionCount S 5 4 = 0 := by decide
  have h5 : arndtCompositionCount S 5 5 = 0 := by decide
  simp [coeff_arndtGF, Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]

-- Positive odd parts are an infinite allowed set. At weight six, (5,1) contributes but
-- equality disqualifies (3,3).
private theorem oddParts : arndtCompositionCount (fun i => i % 2 = 1) 6 2 = 1 ∧
    arndtCompositionCount (fun i => i % 2 = 1) 6 1 = 0 := by decide
