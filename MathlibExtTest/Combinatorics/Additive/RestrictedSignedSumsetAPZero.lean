/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPZero

open Finset MetaMathlibExt

-- The four largest terms give the right endpoint; even the sum of all five
-- nonnegative terms cannot exceed it.
example : 10 ∈ restrictedSignedSumset 4 {0, 1, 2, 3, 4} := by
  refine (mem_restrictedSignedSumset_iff 4 _ _).mpr ⟨fun i => if i = 0 then 0 else 1, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = 0 <;> simp [h]
  · decide
  · decide

example : 11 ∉ restrictedSignedSumset 4 {0, 1, 2, 3, 4} := by
  intro hx
  obtain ⟨c, hc, _, hsum⟩ := (mem_restrictedSignedSumset_iff 4 _ _).mp hx
  have hle : (∑ i ∈ ({0, 1, 2, 3, 4} : Finset ℤ), c i * i) ≤
      ∑ i ∈ ({0, 1, 2, 3, 4} : Finset ℤ), i := by
    apply sum_le_sum
    intro i hi
    have hi₀ : 0 ≤ i := by
      simp only [mem_insert, mem_singleton] at hi
      omega
    rcases hc i hi with h | h | h <;> simp [h] <;> omega
  have htotal : (∑ i ∈ ({0, 1, 2, 3, 4} : Finset ℤ), i) = 10 := by decide
  omega

example : 38 ∈ restrictedSignedSumset 5 {0, 2, 4, 6, 8, 10, 12} := by
  refine (mem_restrictedSignedSumset_iff 5 _ _).mpr
    ⟨fun i => if i = 0 ∨ i = 4 then 0 else 1, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = 0 ∨ i = 4 <;> simp [h]
  · decide
  · decide

-- Exercise the public count at a nonunit common difference and with two extra terms.
example (hap : IsIndexedAP (fun i : Fin 7 => 2 * (i.val : ℤ)) 2) :
    (restrictedSignedSumset 5 (orderedFinset fun i : Fin 7 => 2 * (i.val : ℤ))).card = 41 := by
  have h := card_restrictedSignedSumset_ap_zero 5 7 (by decide) (by decide)
    (fun i : Fin 7 => 2 * (i.val : ℤ)) 2
    (by
      intro i j hij
      have h : i.val < j.val := hij
      change (2 : ℤ) * i.val < 2 * j.val
      omega)
    (by intro i; omega) (by decide) hap
  omega
