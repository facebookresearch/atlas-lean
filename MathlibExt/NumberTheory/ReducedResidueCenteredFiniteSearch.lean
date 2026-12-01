/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReducedResidueLongestAP

/-!
# Finite search for the longest centered reduced-residue progression

The first term is in the centered window. For progressions of length at least two the step
is bounded by the width of that window, and a singleton can always take step one.

## References

* Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
  Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
  pp. 1–19, Section 1, pp. 1–3, for the centered reduced residue window.
  https://math.colgate.edu/~integers/aa6/aa6.pdf
-/

namespace MetaMathlibExt

/-- **Compute the longest centered reduced-residue progression by finite search.** For a natural
modulus `n`, search positive lengths up to `n`, starts in the centered window and steps from `1`
through `n`. The supremum of the lengths that pass the endpoint and coprimality checks is the
longest progression length, with value `0` if none pass. -/
public theorem absLeastAPLength_eq_finset_sup (n : ℕ) :
    let m := -⌈(n : ℚ) / 2⌉
    absLeastAPLength n = ((Finset.Icc 1 n).filter fun s =>
      (List.range n).any (fun b => (List.range n).any (fun d => (List.range s).all fun i =>
        let x : ℤ := m + 1 + b + i * ((d : ℤ) + 1)
        decide (x ≤ m + n ∧ Int.gcd x n = 1))) = true).sup id := by
  intro m
  change longestAPLength m n = _
  unfold longestAPLength
  apply le_antisymm
  · apply csSup_le'
    rintro s ⟨b, d, hd, hw⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Nat.zero_le _
    have hsn := apLength_le hd hw
    apply Finset.le_sup (f := id)
    simp only [Finset.mem_filter, Finset.mem_Icc, List.any_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq]
    have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp (hw 0 hs)).1
    simp only [Nat.cast_zero, zero_mul, add_zero] at hb
    let e := if s = 1 then 1 else d
    have he : 0 < e := by dsimp [e]; split <;> omega
    have he_le : e ≤ n := by
      by_cases h : s = 1
      · simpa only [e, h, ite_true] using hsn
      · have hnext := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hw 1 (by omega))).1).2
        simp only [Nat.cast_one, one_mul] at hnext
        simp [e, h]
        omega
    refine ⟨⟨hs, hsn⟩, (b - (m + 1)).toNat, by omega, e - 1, by omega, fun i hi => ?_⟩
    have hstep : (i : ℤ) * e = (i : ℤ) * d := by
      by_cases h : s = 1
      · have hi0 : i = 0 := by omega
        simp [hi0]
      · simp [e, h]
    have hoffset : m + 1 + ((b - (m + 1)).toNat : ℤ) = b := by omega
    have he' : ((e - 1 : ℕ) : ℤ) + 1 = e := by omega
    rw [hoffset, he', hstep]
    have ht := Finset.mem_filter.mp (hw i hi)
    exact ⟨(Finset.mem_Icc.mp ht.1).2, ht.2⟩
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc, List.any_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at hs
    obtain ⟨_, b, _, d, _, hw⟩ := hs
    refine le_csSup ⟨n, fun _ ⟨_, _, hd, h⟩ => apLength_le hd h⟩
      ⟨m + 1 + b, d + 1, by omega, fun i hi => ?_⟩
    have h := hw i hi
    push_cast
    have hnonneg : 0 ≤ (i : ℤ) * ((d : ℤ) + 1) := by positivity
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h.1⟩, h.2⟩

end MetaMathlibExt
