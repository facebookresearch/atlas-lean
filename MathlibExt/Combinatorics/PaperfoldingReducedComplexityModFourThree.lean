/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BinaryFactorReduction

/-!
# Reduced abelian complexity of paperfolding at lengths three modulo four

At every length $4m+3$ with $m$ a natural number, there are five distinct pairs of
run count and zero count after reduction. Removing each group of four aligned
positions contributes two runs, one of each letter, and leaves just a three-letter
boundary calculation. The odd-start factors realize the four unbalanced signatures;
the even-start factors give the balanced one.

## References

* John M. Campbell, James D. Currie, and Narad Rampersad,
  [Reduced Complexities for Sequences Over Finite Alphabets](https://math.colgate.edu/~integers/aa34/aa34.pdf),
  INTEGERS 26 (2026), Article A34, pp. 1–15, Theorem 3 (lengths three modulo four),
  using the run analysis in Lemmas 4, 7 and 9. Here the paperfolding recurrences give
  the boundary witnesses directly, without Walnut.
* The even-index parity calculations follow the private lemma `paperfoldingSeq_even_add`
  in `MathlibExt.Combinatorics.PaperfoldingReducedComplexity`.
-/

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

local notation "letter" => paperfoldingSeq

private abbrev window (n i : ℕ) : List Bool := (List.range' i n).map letter

private def shiftSignature (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 2 * m, p.2 + m)

-- From one even index to the next even index with the same letter, the two
-- intervening odd-index letters do not affect the two runs removed.
private theorem aligned_signature (m r j : ℕ) :
    let w := (window (4 * m + r) (2 * j + 1)).destutter' (· ≠ ·) (letter (2 * j))
    let v := (window r (2 * (j + 2 * m) + 1)).destutter' (· ≠ ·) (letter (2 * j))
    (w.length, w.count false) = shiftSignature m (v.length, v.count false) := by
  dsimp only
  induction m generalizing j with
  | zero => simp [shiftSignature]
  | succ m ih =>
    have hsame : letter (2 * (j + 2)) = letter (2 * j) := by
      simp only [paperfoldingSeq_even, show (j + 2) % 2 = j % 2 by omega]
    have hflip : letter (2 * (j + 1)) = !letter (2 * j) := by
      rw [paperfoldingSeq_even, paperfoldingSeq_even, ← decide_not, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
    have hsplit : window (4 * (m + 1) + r) (2 * j + 1) =
        letter (2 * j + 1) :: letter (2 * (j + 1)) :: letter (2 * j + 3) ::
        letter (2 * (j + 2)) :: window (4 * m + r) (2 * (j + 2) + 1) := by
      rw [show 4 * (m + 1) + r = 4 * m + r + 1 + 1 + 1 + 1 by omega]
      rfl
    have hstep (a b c : Bool) (w : List Bool) :
        (b :: (!a) :: c :: a :: w).destutter' (· ≠ ·) a =
          a :: (!a) :: w.destutter' (· ≠ ·) a := by
      cases a <;> cases b <;> cases c <;> simp
    specialize ih (j + 2)
    rw [hsame, show j + 2 + 2 * m = j + 2 * (m + 1) by omega] at ih
    rw [hsplit, hflip, hsame, hstep]
    let w := (window (4 * m + r) (2 * (j + 2) + 1)).destutter' (· ≠ ·) (letter (2 * j))
    have hpair :
        let v := letter (2 * j) :: (!letter (2 * j)) :: w
        (v.length, v.count false) = shiftSignature 1 (w.length, w.count false) := by
      dsimp only
      generalize letter (2 * j) = a
      cases a <;> simp [shiftSignature]
    rw [hpair, ih]
    simp [shiftSignature]
    omega

private theorem even_start_signature (m j : ℕ) :
    let w := (window (4 * m + 3) (2 * j)).destutter (· ≠ ·)
    (w.length, w.count false) = (2 * m + 2, m + 1) := by
  dsimp only
  have hflip : letter (2 * (j + 2 * m + 1)) = !letter (2 * j) := by
    rw [paperfoldingSeq_even, paperfoldingSeq_even, ← decide_not, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega
  rw [show window (4 * m + 3) (2 * j) = letter (2 * j) :: window (4 * m + 2) (2 * j + 1)
    by rfl, List.destutter_cons', aligned_signature]
  rw [show window 2 (2 * (j + 2 * m) + 1) =
    [letter (2 * (j + 2 * m) + 1), letter (2 * (j + 2 * m + 1))] by rfl, hflip]
  generalize letter (2 * j) = a
  generalize letter (2 * (j + 2 * m) + 1) = b
  cases a <;> cases b <;> simp [shiftSignature] <;> omega

private theorem odd_start_signature (m j : ℕ) :
    let w := (window (4 * m + 3) (2 * j + 1)).destutter (· ≠ ·)
    let v := [letter j, letter (2 * (j + 1)), letter (j + 2 * m + 1)].destutter (· ≠ ·)
    (w.length, w.count false) = shiftSignature m (v.length, v.count false) := by
  dsimp only
  have hsplit : window (4 * m + 3) (2 * j + 1) =
      letter j :: letter (2 * (j + 1)) :: window (4 * m + 1) (2 * (j + 1) + 1) := by
    rw [← paperfoldingSeq_odd j]
    rfl
  have htail := aligned_signature m 1 (j + 1)
  dsimp only at htail
  rw [show window 1 (2 * (j + 1 + 2 * m) + 1) = [letter (j + 2 * m + 1)] by
    rw [← paperfoldingSeq_odd (j + 2 * m + 1), show j + 1 + 2 * m = j + 2 * m + 1 by omega]
    rfl] at htail
  rw [hsplit, List.destutter_cons_cons, List.destutter_cons_cons]
  by_cases h : letter j = letter (2 * (j + 1))
  · simpa [h] using htail
  · simp only [ite_eq_left h]
    have hlen := congrArg Prod.fst htail
    have hcount := congrArg Prod.snd htail
    simp only [shiftSignature] at hlen hcount
    simp only [List.length_cons, List.count_cons, shiftSignature, Prod.mk.injEq]
    omega

-- Fixing the parity of `t` fixes one endpoint; the other can then be chosen using
-- a letter at an arbitrarily large index of that parity.
private theorem exists_letter_mod_two (N : ℕ) (a b : Bool) :
    ∃ i, N ≤ i ∧ i % 2 = a.toNat ∧ letter i = b := by
  cases a
  · refine ⟨2 * (2 * N + b.toNat), by omega, by simp, ?_⟩
    rw [paperfoldingSeq_even]
    cases b <;> simp
  · refine ⟨2 * (2 * (2 * N + b.toNat)) + 1, by omega, by simp, ?_⟩
    rw [paperfoldingSeq_odd, paperfoldingSeq_even]
    cases b <;> simp

private theorem equal_endpoints (m : ℕ) (a b : Bool) :
    ∃ j, letter j = b ∧ letter (2 * (j + 1)) = a ∧ letter (j + 2 * m + 1) = b := by
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  cases a
  · let p := decide (m % 2 = b.toNat)
    obtain ⟨t, _, ht, hb⟩ := exists_letter_mod_two 0 p b
    refine ⟨2 * t + 1, (paperfoldingSeq_odd t).trans hb, ?_, ?_⟩
    · rw [paperfoldingSeq_even]
      simp [show (2 * t + 1 + 1) % 2 = 0 by omega]
    · rw [show 2 * t + 1 + 2 * m + 1 = 2 * (t + m + 1) by omega, paperfoldingSeq_even]
      dsimp [p] at ht
      -- Choose the parity of `t` so that the second endpoint is `b`.
      cases b <;> rcases hpar with hm | hm <;> simp [hm] at ht ⊢ <;> omega
  · let p := decide (m % 2 ≠ b.toNat)
    obtain ⟨s, hs, hp, hb⟩ := exists_letter_mod_two m p b
    let t := s - m
    have ht : t + m = s := by dsimp [t]; omega
    refine ⟨2 * t, ?_, ?_, ?_⟩
    · rw [paperfoldingSeq_even]
      dsimp [p] at hp
      cases b <;> rcases hpar with hm | hm <;> simp [hm] at hp ⊢ <;> omega
    · rw [paperfoldingSeq_even]
      simp [show (2 * t + 1) % 2 = 1 by omega]
    · rwa [show 2 * t + 2 * m + 1 = 2 * s + 1 by omega, paperfoldingSeq_odd]

private def signatures (m : ℕ) : Finset (ℕ × ℕ) :=
  {(2 * m + 1, m), (2 * m + 1, m + 1), (2 * m + 2, m + 1),
    (2 * m + 3, m + 1), (2 * m + 3, m + 2)}

private theorem signature_range (m : ℕ) :
    (Set.range fun i =>
      let w := (window (4 * m + 3) i).destutter (· ≠ ·)
      (w.length, w.count false)) = (signatures m : Set (ℕ × ℕ)) := by
  classical
  ext p
  simp only [Set.mem_range, Finset.mem_coe, signatures, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · rw [even_start_signature]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [odd_start_signature]
      generalize letter j = a, letter (2 * (j + 1)) = b, letter (j + 2 * m + 1) = c
      cases a <;> cases b <;> cases c <;>
        simp [List.destutter_cons', shiftSignature, Nat.add_comm]
  · have realize (a b : Bool) : ∃ i,
        let w := (window (4 * m + 3) i).destutter (· ≠ ·)
        let v := [b, a, b].destutter (· ≠ ·)
        (w.length, w.count false) = shiftSignature m (v.length, v.count false) := by
      obtain ⟨j, hl, ha, hr⟩ := equal_endpoints m a b
      refine ⟨2 * j + 1, ?_⟩
      dsimp only
      rw [odd_start_signature, hl, ha, hr]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · simpa [List.destutter_cons', shiftSignature, Nat.add_comm] using realize true true
    · simpa [List.destutter_cons', shiftSignature, Nat.add_comm] using realize false false
    · exact ⟨2 * 0, even_start_signature m 0⟩
    · simpa [List.destutter_cons', shiftSignature, Nat.add_comm] using realize false true
    · simpa [List.destutter_cons', shiftSignature, Nat.add_comm] using realize true false

/-- **Reduced abelian complexity of the paperfolding word at lengths 3 mod 4.** Let $f$ be the
regular paperfolding sequence and let $\rho^{\mathrm{ab,red}}_f(n)$ be the number of reductions
of length-$n$ factors of $f$, counted up to rearrangement of their letters. For every natural
number $n \equiv 3 \pmod 4$, $\rho^{\mathrm{ab,red}}_f(n) = 5$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 3. -/
public theorem rhoAbRed_paperfolding_mod_four_three (n : ℕ)
    (h : n % 4 = 3) :
    rhoAbRed paperfoldingSeq n = 5 := by
  let m := n / 4
  rw [show n = 4 * m + 3 by omega, rhoAbRed_eq_ncard_range]
  simp_rw [redWord_factorList_eq_destutter]
  rw [signature_range, Set.ncard_coe_finset]
  simp only [signatures]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega)]
  simp

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
