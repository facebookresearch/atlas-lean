/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CoefficientSupportPeriod

open CoefficientSupport

private def pairSequence (i j n : ℕ) : ℕ := if n = i ∨ n = j then 1 else 0

private lemma pairSequence_mem_support {i j n : ℕ} :
    n ∈ Function.support (pairSequence i j) ↔ n = i ∨ n = j := by
  by_cases h : n = i ∨ n = j <;> simp [Function.mem_support, pairSequence, h]

private lemma span_le_sub_of_pair {i j d : ℕ} (hij : i < j)
    (h : HasSpan (pairSequence i j) d) : d ≤ j - i := by
  obtain ⟨_, r, hr⟩ := h
  have hi := hr i (pairSequence_mem_support.mpr (Or.inl rfl))
  have hj := hr j (pairSequence_mem_support.mpr (Or.inr rfl))
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
    ((Nat.modEq_iff_dvd' hij.le).mp (hi.trans hj.symm))

-- The support need not contain zero, and its period is not the gcd of its indices.
example : IsPeriod (pairSequence 2 6) 4 := by
  refine ⟨⟨by decide, 2, ?_⟩, ?_⟩
  · intro n hn
    rcases pairSequence_mem_support.mp hn with rfl | rfl <;> decide
  · intro d hd
    exact span_le_sub_of_pair (by decide : 2 < 6) hd

example : IsAperiodic (pairSequence 2 3) := by
  refine ⟨⟨by decide, 2, ?_⟩, ?_⟩
  · intro n hn
    rcases pairSequence_mem_support.mp hn with rfl | rfl <;> decide
  · intro d hd
    exact span_le_sub_of_pair (by decide : 2 < 3) hd

example : ¬ HasSpan (pairSequence 2 6) 0 := fun h => Nat.lt_irrefl 0 h.1

example (p : ℕ) : ¬ IsPeriod (fun _ : ℕ => (0 : ℕ)) p := by
  apply not_isPeriod_of_subsingleton_support
  simp [Function.support]

example (p : ℕ) : ¬ IsPeriod (pairSequence 4 4) p := by
  apply not_isPeriod_of_subsingleton_support
  intro n hn m hm
  have hn' : n = 4 := by simpa using (pairSequence_mem_support.mp hn)
  have hm' : m = 4 := by simpa using (pairSequence_mem_support.mp hm)
  exact hn'.trans hm'.symm
