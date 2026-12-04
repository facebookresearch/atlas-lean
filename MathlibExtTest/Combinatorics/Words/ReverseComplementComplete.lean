/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.ReverseComplementComplete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for reverse-complement-complete words

Concrete checks over `Bool` with the complement `not` and over `Fin 4` with the complement
`Fin.rev`: `rc`, `palindromes`, `rcSeq`, `windows`, `IsRCComplete` and `minLength` are each
evaluated directly on small inputs, with positive and negative examples, and the main theorems
are instantiated.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.ReverseComplementComplete

open MetaMathlibExt.ReverseComplement InfiniteWord

/-! ### `rc` -/

example : rc not ![true, false, false] = ![true, true, false] := by decide

example : rc not ![true, false, false] ≠ ![false, true, true] := by decide

example : rc not ![true, false] = ![true, false] := by decide

example : rc (Fin.rev : Fin 4 → Fin 4) ![0, 1] = ![2, 3] := by decide

/-! ### `palindromes` -/

example : ![true, false] ∈ palindromes not 2 := by decide

example : ![true, true] ∉ palindromes not 2 := by decide

example : (palindromes not 2).card = 2 := by decide

example : (palindromes not 3).card = 0 := by decide

example : (palindromes (Fin.rev : Fin 4 → Fin 4) 2).card = 4 := by decide

/-! ### `rcSeq` and `windows` -/

/-- **Test sequence `true, false, false`.** The binary sequence `true, false, false`, read with
`2` windows of length `2`; positions from `3` on hold `false`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (definition of
an RC complete sequence). -/
def tff : ℕ → Bool := fun n => [true, false, false].getD n false

example : (List.range 3).map (rcSeq not 2 2 tff) = [true, true, false] := by decide

example : (List.range 3).map (rcSeq not 2 2 tff) ≠ [false, false, true] := by decide

example : windows 2 2 tff = [![true, false], ![false, false]] := by decide

example : windows 2 2 tff ≠ [![false, false], ![true, false]] := by decide

example : windows 2 2 (rcSeq not 2 2 tff) = [![true, true], ![true, false]] := by decide

example : windows 1 3 tff = [![true], ![false], ![false]] := by decide

/-! ### `IsRCComplete` -/

/-- **Test sequence `true, true, false, true`.** The binary sequence `true, true, false, true`,
read with `3` windows of length `2`; positions from `4` on hold `false`.

Source: Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (definition of
an RC complete sequence). -/
def ttft : ℕ → Bool := fun n => [true, true, false, true].getD n false

example : IsRCComplete not 2 3 ttft := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete not 2 2 ttft := by
  unfold IsRCComplete
  decide

example : IsRCComplete not 1 1 fun _ => true := by
  unfold IsRCComplete
  decide

example : ¬ IsRCComplete not 2 1 fun _ => true := by
  unfold IsRCComplete
  decide

/-! ### `minLength` -/

example : minLength not 1 = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨fun _ => true, by unfold IsRCComplete; decide⟩
  · rw [Nat.one_le_iff_ne_zero, minLength, Ne, Nat.sInf_eq_zero]
    rintro (⟨u, hu⟩ | he)
    · obtain ⟨i, hi, -⟩ := hu ![true]
      exact Nat.not_lt_zero i hi
    · exact (Set.eq_empty_iff_forall_notMem.1 he) 1 ⟨fun _ => true, by
        unfold IsRCComplete; decide⟩

example : minLength not 2 ≤ 3 := Nat.sInf_le ⟨ttft, by unfold IsRCComplete; decide⟩

example : minLength not 2 = 3 := by
  have hle : minLength not 2 ≤ 3 := Nat.sInf_le ⟨ttft, by unfold IsRCComplete; decide⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Bool, IsRCComplete not 2 (minLength not 2) u :=
    Nat.sInf_mem (s := {t | ∃ u : ℕ → Bool, IsRCComplete not 2 t u}) ⟨3, ttft, by
      unfold IsRCComplete; decide⟩
  have h := card_pow_add_card_palindromes_le Bool.not_not hu
  have hp : (palindromes not 2).card = 2 := by decide
  simp only [Fintype.card_bool, hp] at h
  omega

/-! ### Main theorems -/

example : (palindromes (Fin.rev : Fin 4 → Fin 4) 3).card = 0 :=
  card_palindromes_odd (fun a h => by fin_cases a <;> simp_all) 1

example : (palindromes (Fin.rev : Fin 4 → Fin 4) 4).card = 16 :=
  card_palindromes_even Fin.rev_involutive 2

example : 2 * minLength not 3 = 8 :=
  two_mul_minLength_odd Bool.not_not (by decide) 1

example : 2 * minLength (Fin.rev : Fin 4 → Fin 4) 3 = 64 :=
  two_mul_minLength_odd Fin.rev_involutive (fun a h => by fin_cases a <;> simp_all) 1

example {t : ℕ} {u : ℕ → Fin 4} (h : IsRCComplete Fin.rev 4 t u) : 4 ^ 4 + 4 ^ 2 < 2 * t := by
  have := card_pow_add_lt_two_mul_even Fin.rev_involutive
    (fun a h => by fin_cases a <;> simp_all) (x := 0) (y := 1) (by decide) (by decide)
    (n := 1) le_rfl h
  simpa using this

example : ¬ (windows 2 3 ttft ++ windows 2 3 (rcSeq not 2 3 ttft)).Nodup := by decide

example : ¬ (2 * 3 = Fintype.card Bool ^ 2) := fun h =>
  absurd ((two_mul_eq_card_pow_iff Bool.not_not (u := ttft)
    (by unfold IsRCComplete; decide)).1 h).1 (by decide)

example : 2 * 1 = Fintype.card Bool ^ 1 :=
  (two_mul_eq_card_pow_iff Bool.not_not (u := fun _ => true)
    (by unfold IsRCComplete; decide)).2 (by decide)

example : IsRCComplete not 1 1 fun _ => true :=
  isRCComplete_of_forall_mem Bool.not_not (by decide)

example : factor (rcSeq not 2 2 tff) 2 0 = rc not (factor tff 2 1) :=
  factor_rcSeq not tff (by decide)

example : Fin.tail (factor tff 2 0) = Fin.init (factor tff 2 1) :=
  tail_factor_eq_init_factor tff 1 0

example : ∃ t, ∃ u : ℕ → Bool, IsRCComplete not 4 t u := exists_isRCComplete not 4

end MathlibExtTest.Combinatorics.Words.ReverseComplementComplete
