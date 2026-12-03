/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedResidueCenteredAPWitness
import MathlibExt.NumberTheory.ReducedResidueEvenSquarefreeBounds

open MetaMathlibExt

-- To rule out a progression of length s ≥ 2, it suffices to check the finitely many possible
-- starts and steps, since the difference between the first and last terms is at most n - 1.
private theorem absLeastAPLength_lt_of_finite_check {n s : ℕ} {m : ℤ}
    (hm : -⌈(n : ℚ) / 2⌉ = m) (hs : 2 ≤ s)
    (hcheck : ¬ ∃ b : Fin n, ∃ d : Fin ((n - 1) / (s - 1)), ∀ i : Fin s,
      let x : ℤ := m + 1 + (b : ℕ) + (i : ℕ) * ((d : ℕ) + 1)
      x ≤ m + n ∧ Int.gcd x n = 1) : absLeastAPLength n < s := by
  by_contra! h
  obtain ⟨b, d, hd, hap⟩ := (le_absLeastAPLength_iff (by omega)).mp h
  rw [hm] at hap
  have hlo : m + 1 ≤ b := by simpa using (hap ⟨0, by omega⟩).1
  have hhi : b ≤ m + n := by simpa using (hap ⟨0, by omega⟩).2.1
  have hlast : b + ((s - 1 : ℕ) : ℤ) * d ≤ m + n := (hap ⟨s - 1, by omega⟩).2.1
  have hstep : d ≤ (n - 1) / (s - 1) := by
    apply Nat.le_div_iff_mul_le (by omega : 0 < s - 1) |>.2
    have hbound : (d : ℤ) * ((s - 1 : ℕ) : ℤ) ≤ (n : ℤ) - 1 := by
      rw [mul_comm]
      omega
    exact_mod_cast (show (d : ℤ) * ((s - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) by omega)
  apply hcheck
  refine ⟨⟨(b - (m + 1)).toNat, by omega⟩, ⟨d - 1, by omega⟩, fun i => ?_⟩
  dsimp
  rw [show m + 1 + ((b - (m + 1)).toNat : ℤ) = b by omega,
    show ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) by omega]
  exact (hap i).2

-- For n = 30, P = 5 and d = 6. The lower bound 3 is sharp, witnessed by -13, -7, -1.
example : absLeastAPLength 30 = 3 := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ (absLeastAPLength_lt_of_finite_check (m := -15)
      (by norm_num) (by decide : 2 ≤ 4) (by decide +kernel))
  · apply (le_absLeastAPLength_iff (by decide : 0 < 3)).mpr
    refine ⟨-13, 6, by decide, ?_⟩
    rw [show (-⌈((30 : ℕ) : ℚ) / 2⌉ : ℤ) = -15 by norm_num]
    decide

-- For n = 210, P = 7 and d = 30 ≥ 2P. A length-six witness starts at -103 with step 30;
-- no length-seven progression survives the finite search.
example : absLeastAPLength 210 = 6 := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ (absLeastAPLength_lt_of_finite_check (m := -105)
      (by norm_num) (by decide : 2 ≤ 7) (by decide +kernel))
  · apply (le_absLeastAPLength_iff (by decide : 0 < 6)).mpr
    refine ⟨-103, 30, by decide, ?_⟩
    rw [show (-⌈((210 : ℕ) : ℚ) / 2⌉ : ℤ) = -105 by norm_num]
    decide

-- A client can obtain the equality directly from the final clause of the public theorem.
example : absLeastAPLength 210 = 6 := by
  have h := (absLeastAPLength_even_squarefree_bounds (n := 210)
    (by decide) (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  exact h.trans (by decide +kernel)
