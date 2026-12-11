/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Ideal.BigOperators

/-!
# Convolution with a unit preserves membership in an ideal filtration

Let `I 0 ≤ I 1 ≤ ⋯` be an increasing chain of ideals and `c j = ∑_{l ≤ j} a (j - l) * b l` (for `j ≤ m`)
with `b 0` a unit. Then `c j ∈ I j` for all `j ≤ m` if and only if `a j ∈ I j` for all `j ≤ m`
(truncated power-series division by a unit preserves the filtration).

## Main declarations

* `Ideal.forall_convolution_mem_iff_of_isUnit`
-/

@[expose] public section

open scoped BigOperators

namespace Ideal

/-- For an increasing chain of ideals `I j`, coefficients `c j = a j * b 0 + ∑_{l=1}^{j} a (j - l) * b l` with
`b 0` a unit satisfy `c j ∈ I j` for all `j ≤ m` iff `a j ∈ I j` for all `j ≤ m`. -/
theorem forall_convolution_mem_iff_of_isUnit
    {R : Type*} [CommRing R] (m : ℕ)
    (I : ℕ → Ideal R) (a b c : ℕ → R)
    (hI : ∀ {i j : ℕ}, i ≤ j → I i ≤ I j)
    (hb : IsUnit (b 0))
    (hc : ∀ j ≤ m,
      c j = a j * b 0 +
        ∑ l ∈ Finset.Icc 1 j, a (j - l) * b l) :
    (∀ j ≤ m, c j ∈ I j) ↔ ∀ j ≤ m, a j ∈ I j := by
  rcases hb with ⟨u, hu⟩
  constructor
  · intro hcmem j
    refine Nat.strong_induction_on j ?_
    intro j ih hjm
    have hsum :
        (∑ l ∈ Finset.Icc 1 j, a (j - l) * b l) ∈ I j := by
      refine (I j).sum_mem ?_
      intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hlj⟩
      have hlt : j - l < j := by
        omega
      have ha0 : a (j - l) ∈ I (j - l) :=
        ih (j - l) hlt ((Nat.sub_le j l).trans hjm)
      have ha : a (j - l) ∈ I j :=
        hI (Nat.sub_le j l) ha0
      simpa [smul_eq_mul, mul_comm] using
        (I j).smul_mem (b l) ha
    have hcj : c j ∈ I j := hcmem j hjm
    rw [hc j hjm] at hcj
    have hlead : a j * b 0 ∈ I j := by
      have hdiff := (I j).sub_mem hcj hsum
      simpa using hdiff
    have hinv : (↑(u⁻¹) : R) * (a j * b 0) ∈ I j := by
      simpa only [smul_eq_mul] using
        (I j).smul_mem (↑(u⁻¹) : R) hlead
    have hmem :
        (↑(u⁻¹) : R) * (a j * (↑u : R)) ∈ I j := by
      simpa [hu] using hinv
    have heq :
        (↑(u⁻¹) : R) * (a j * (↑u : R)) = a j := by
      calc
        (↑(u⁻¹) : R) * (a j * (↑u : R)) =
            a j * ((↑(u⁻¹) : R) * (↑u : R)) := by
              ac_rfl
        _ = a j := by simp
    rw [heq] at hmem
    exact hmem
  · intro hamem j hjm
    rw [hc j hjm]
    apply (I j).add_mem
    · simpa [smul_eq_mul, mul_comm] using
        (I j).smul_mem (b 0) (hamem j hjm)
    · refine (I j).sum_mem ?_
      intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hlj⟩
      have ha0 : a (j - l) ∈ I (j - l) :=
        hamem (j - l) ((Nat.sub_le j l).trans hjm)
      have ha : a (j - l) ∈ I j :=
        hI (Nat.sub_le j l) ha0
      simpa [smul_eq_mul, mul_comm] using
        (I j).smul_mem (b l) ha

end Ideal
