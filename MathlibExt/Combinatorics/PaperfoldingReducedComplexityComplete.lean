/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PaperfoldingReducedComplexity
import Mathlib.Data.List.Iterate

/-!
# Remaining reduced complexities of the paperfolding word

Proves the remaining four statements from John M. Campbell, James D. Currie, and Narad Rampersad,
*Reduced Complexities for Sequences Over Finite Alphabets*, INTEGERS 26 (2026), Article A34:

* `rhoRed_paperfolding_eight_mul_add_three` (Lemma 7): `ρ^red_f(8n + 3) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_eight_mul_add_five` (Lemma 8): `ρ^red_f(8n + 5) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_eight_mul_add_seven` (Lemma 9): `ρ^red_f(8n + 7) = 6` for all `n : ℕ`.
* `rhoRed_paperfolding_mod_eight` (Theorem 2): for every `n ≥ 2`, `ρ^red_f(n) = 4` when
  `n % 8 ∈ {0, 1, 2, 4, 6}` and `ρ^red_f(n) = 6` when `n % 8 ∈ {3, 5, 7}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

open InfiniteWord

private theorem redWord_skip_middle (a b c : Bool) (w : List Bool) (h : c = !a) :
    redWord (a :: b :: c :: w) = a :: redWord (c :: w) := by
  subst c
  cases a <;> cases b <;> simp [redWord]

private theorem paperfoldingSeq_even_add (j m : ℕ) (hm : m % 2 = 1) :
    paperfoldingSeq (2 * (j + m)) = !paperfoldingSeq (2 * j) := by
  rw [paperfoldingSeq_even, paperfoldingSeq_even, ← decide_not, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

private theorem factorList_succ (n i : ℕ) :
    factorList paperfoldingSeq (n + 1) i =
      paperfoldingSeq i :: factorList paperfoldingSeq n (i + 1) := by
  simp only [factorList, List.ofFn_succ, factor_apply, Fin.val_zero, Nat.add_zero]
  congr 2
  funext s
  change paperfoldingSeq (i + (s.val + 1)) = paperfoldingSeq (i + 1 + s.val)
  rw [Nat.add_right_comm, Nat.add_assoc]

private theorem redWord_cons_iterate (a b : Bool) (w : List Bool) (k : ℕ)
    (h : redWord (b :: w) = List.iterate Bool.not b k) :
    redWord (a :: b :: w) =
      List.iterate Bool.not a (k + (decide (a ≠ b)).toNat) := by
  cases a <;> cases b <;> simp [redWord, h]

private theorem red_factor_one (i : ℕ) :
    redWord (factorList paperfoldingSeq 1 i) = List.iterate Bool.not (paperfoldingSeq i) 1 := by
  simp [factorList, redWord]

private theorem red_factor_succ (k i a : ℕ)
    (h : redWord (factorList paperfoldingSeq (k + 1) (i + 1)) =
      List.iterate Bool.not (paperfoldingSeq (i + 1)) a) :
    redWord (factorList paperfoldingSeq (k + 1 + 1) i) =
      List.iterate Bool.not (paperfoldingSeq i)
        (a + (decide (paperfoldingSeq i ≠ paperfoldingSeq (i + 1))).toNat) := by
  simp only [factorList_succ] at h ⊢
  exact redWord_cons_iterate _ _ _ _ h

private theorem red_factor_even_start (k j r a : ℕ)
    (h : redWord (factorList paperfoldingSeq (r + 1) (2 * (j + k))) =
      List.iterate Bool.not (paperfoldingSeq (2 * (j + k))) a) :
    redWord (factorList paperfoldingSeq (2 * k + r + 1) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (k + a) := by
  induction k generalizing j with
  | zero => simpa using h
  | succ k ih =>
    have htail := ih (j + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h)
    have hstep : factorList paperfoldingSeq (2 * (k + 1) + r + 1) (2 * j) =
        paperfoldingSeq (2 * j) :: paperfoldingSeq (2 * j + 1) ::
          factorList paperfoldingSeq (2 * k + r + 1) (2 * (j + 1)) := by
      rw [show 2 * (k + 1) + r + 1 = (2 * k + r + 1) + 1 + 1 by omega, factorList_succ,
        factorList_succ, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    rw [hstep, show 2 * k + r + 1 = (2 * k + r) + 1 by omega, factorList_succ,
      redWord_skip_middle _ _ _ _ (paperfoldingSeq_even_add j 1 rfl), ← factorList_succ,
      show (2 * k + r) + 1 = 2 * k + r + 1 by omega, htail,
      paperfoldingSeq_even_add j 1 rfl]
    simp only [Nat.succ_add, List.iterate]

private theorem red_even_length_even_start (k j : ℕ) :
    redWord (factorList paperfoldingSeq (2 * (k + 1)) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j))
        (k + 1 + (decide (paperfoldingSeq (2 * (j + k)) ≠
          paperfoldingSeq (2 * (j + k) + 1))).toNat) := by
  have h1 : redWord (factorList paperfoldingSeq 2 (2 * (j + k))) =
      List.iterate Bool.not (paperfoldingSeq (2 * (j + k)))
        (1 + (decide (paperfoldingSeq (2 * (j + k)) ≠
          paperfoldingSeq (2 * (j + k) + 1))).toNat) :=
    red_factor_succ 0 (2 * (j + k)) 1 (red_factor_one _)
  simpa only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.add_assoc] using
    red_factor_even_start k j 1 _ h1

private theorem altWord_injective (base : ℕ) (hbase : 1 ≤ base) :
    Function.Injective (fun p : Bool × Fin 3 => List.iterate Bool.not p.1 (base + p.2.val)) := by
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h
  have hlen : base + r₁.val = base + r₂.val := by
    have := congrArg List.length h
    simpa [List.length_iterate] using this
  have hr : r₁ = r₂ := Fin.ext (by omega)
  subst hr
  have hhead : a₁ = a₂ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : base + r₁.val ≠ 0)
    dsimp only at h
    rw [hm] at h
    simp only [List.iterate] at h
    exact (List.cons.inj h).1
  subst hhead
  rfl

private theorem exists_letter_mod_two (N : ℕ) (a b : Bool) :
    ∃ i, N ≤ i ∧ i % 2 = a.toNat ∧ paperfoldingSeq i = b := by
  cases a
  · refine ⟨2 * (2 * N + b.toNat), by omega, by simp, ?_⟩
    rw [paperfoldingSeq_even]
    cases b <;> simp
  · refine ⟨2 * (2 * (2 * N + b.toNat)) + 1, by omega, by simp, ?_⟩
    rw [paperfoldingSeq_odd, paperfoldingSeq_even]
    cases b <;> simp

private theorem equal_endpoints_mod_four_three (m : ℕ) (a b : Bool) :
    ∃ j, paperfoldingSeq j = b ∧ paperfoldingSeq (2 * (j + 1)) = a ∧
      paperfoldingSeq (j + 2 * m + 1) = b := by
  have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
  cases a
  · let p := decide (m % 2 = b.toNat)
    obtain ⟨t, _, ht, hb⟩ := exists_letter_mod_two 0 p b
    refine ⟨2 * t + 1, (paperfoldingSeq_odd t).trans hb, ?_, ?_⟩
    · rw [paperfoldingSeq_even]
      simp [show (2 * t + 1 + 1) % 2 = 0 by omega]
    · rw [show 2 * t + 1 + 2 * m + 1 = 2 * (t + m + 1) by omega, paperfoldingSeq_even]
      dsimp [p] at ht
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

private theorem red_mod_four_three_even_start (m j : ℕ) :
    redWord (factorList paperfoldingSeq (4 * m + 3) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (2 * m + 2) := by
  have h := red_factor_even_start (2 * m + 1) j 0 1 (red_factor_one _)
  simpa only [show 2 * (2 * m + 1) + 0 + 1 = 4 * m + 3 by omega,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega] using h

private theorem red_mod_four_three_odd_start (m j : ℕ) :
    redWord (factorList paperfoldingSeq (4 * m + 3) (2 * j + 1)) =
      List.iterate Bool.not (paperfoldingSeq j)
        (2 * m + 1 +
          (decide (paperfoldingSeq (2 * (j + 1)) ≠ paperfoldingSeq (j + 2 * m + 1))).toNat +
          (decide (paperfoldingSeq j ≠ paperfoldingSeq (2 * (j + 1)))).toNat) := by
  have hlast : paperfoldingSeq (2 * (j + 1 + 2 * m)) = paperfoldingSeq (2 * (j + 1)) := by
    have hp : (j + 1 + 2 * m) % 2 = (j + 1) % 2 := by omega
    simp only [paperfoldingSeq_even, hp]
  have htail := red_even_length_even_start (2 * m) (j + 1)
  rw [hlast, show 2 * (j + 1 + 2 * m) + 1 = 2 * (j + 2 * m + 1) + 1 by omega,
    paperfoldingSeq_odd] at htail
  have hred := red_factor_succ (4 * m + 1) (2 * j + 1) _ (by
    simpa only [show 4 * m + 1 + 1 = 2 * (2 * m + 1) by omega,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using htail)
  simpa only [show 4 * m + 1 + 1 + 1 = 4 * m + 3 by omega,
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, paperfoldingSeq_odd] using hred

private theorem rhoRed_paperfolding_four_mul_add_three (m : ℕ) :
    rhoRed paperfoldingSeq (4 * m + 3) = 6 := by
  rw [rhoRed, factorSet, ← Set.range_comp]
  change (Set.range (fun i => redWord (factorList paperfoldingSeq (4 * m + 3) i))).ncard = 6
  have hrange :
      Set.range (fun i => redWord (factorList paperfoldingSeq (4 * m + 3) i)) =
        Set.range (fun p : Bool × Fin 3 => List.iterate Bool.not p.1 (2 * m + 1 + p.2.val)) := by
    ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
      · refine ⟨⟨paperfoldingSeq (2 * j), ⟨1, by omega⟩⟩, ?_⟩
        rw [red_mod_four_three_even_start]
        rfl
      · rw [red_mod_four_three_odd_start]
        set d1 := (decide (paperfoldingSeq (2 * (j + 1)) ≠ paperfoldingSeq (j + 2 * m + 1))).toNat
        set d2 := (decide (paperfoldingSeq j ≠ paperfoldingSeq (2 * (j + 1)))).toNat
        have hd1 : d1 ≤ 1 := Bool.toNat_le _
        have hd2 : d2 ≤ 1 := Bool.toNat_le _
        refine ⟨⟨paperfoldingSeq j, ⟨d1 + d2, by omega⟩⟩, ?_⟩
        simp only [Nat.add_assoc]
    · rintro ⟨⟨a, ⟨r, hr⟩⟩, rfl⟩
      rcases r with _ | _ | _ | r
      · obtain ⟨j, hj, ha, hr'⟩ := equal_endpoints_mod_four_three m a a
        refine ⟨2 * j + 1, ?_⟩
        rw [red_mod_four_three_odd_start, hj, ha, hr']
        simp
      · refine ⟨2 * a.toNat, ?_⟩
        rw [red_mod_four_three_even_start, paperfoldingSeq_even]
        cases a <;> simp
      · obtain ⟨j, hj, ha, hr'⟩ := equal_endpoints_mod_four_three m (!a) a
        refine ⟨2 * j + 1, ?_⟩
        rw [red_mod_four_three_odd_start, hj, ha, hr']
        cases a <;> simp
      · omega
  rw [hrange, Set.ncard_range_of_injective (altWord_injective (2 * m + 1) (by omega))]
  simp [Nat.card_eq_fintype_card]

private theorem red_eight_mul_add_five_even_start (n j : ℕ) :
    redWord (factorList paperfoldingSeq (8 * n + 5) (2 * j)) =
      List.iterate Bool.not (paperfoldingSeq (2 * j)) (4 * n + 3) := by
  have h := red_factor_even_start (4 * n + 2) j 0 1 (red_factor_one _)
  simpa only [show 2 * (4 * n + 2) + 0 + 1 = 8 * n + 5 by omega,
    show 4 * n + 2 + 1 = 4 * n + 3 by omega] using h

private theorem red_eight_mul_add_five_odd_start (n j : ℕ) :
    redWord (factorList paperfoldingSeq (8 * n + 5) (2 * j + 1)) =
      List.iterate Bool.not (paperfoldingSeq j)
        (4 * n + 2 +
          (decide (paperfoldingSeq (2 * j) ≠ paperfoldingSeq (j + 4 * n + 2))).toNat +
          (decide (paperfoldingSeq j ≠ !paperfoldingSeq (2 * j))).toNat) := by
  have hlast : paperfoldingSeq (2 * (j + 1 + (4 * n + 1))) = paperfoldingSeq (2 * j) := by
    have hp : (j + 1 + (4 * n + 1)) % 2 = j % 2 := by omega
    simp only [paperfoldingSeq_even, hp]
  have htail := red_even_length_even_start (4 * n + 1) (j + 1)
  rw [hlast, show 2 * (j + 1 + (4 * n + 1)) + 1 = 2 * (j + 4 * n + 2) + 1 by omega,
    paperfoldingSeq_odd] at htail
  have hred := red_factor_succ (8 * n + 3) (2 * j + 1) _ (by
    simpa only [show 8 * n + 3 + 1 = 2 * (4 * n + 1 + 1) by omega,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega] using htail)
  simpa only [show 8 * n + 3 + 1 + 1 = 8 * n + 5 by omega,
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, paperfoldingSeq_even_add j 1 rfl,
    paperfoldingSeq_odd, show 4 * n + 1 + 1 = 4 * n + 2 by omega] using hred

private theorem exists_odd_pair_eight_mul_add_five (n : ℕ) (a : Bool) :
    ∃ t, paperfoldingSeq t = a ∧ paperfoldingSeq (t + (2 * n + 1)) = !a := by
  by_cases hn : n % 2 = 0
  · by_cases ha : a = false
    · subst ha
      refine ⟨2 * ((2 + 4 - n % 4) % 4), ?_, ?_⟩
      · rw [paperfoldingSeq_even]
        simp only [decide_eq_false_iff_not]; omega
      · rw [show 2 * ((2 + 4 - n % 4) % 4) + (2 * n + 1) =
            2 * ((2 + 4 - n % 4) % 4 + n) + 1 by omega,
          paperfoldingSeq_odd,
          show (2 + 4 - n % 4) % 4 + n = 2 * (((2 + 4 - n % 4) % 4 + n) / 2) by omega,
          paperfoldingSeq_even]
        simp only [Bool.not_false, decide_eq_true_eq]; omega
    · have ha' : a = true := by cases a <;> simp_all
      subst ha'
      let u' : ℕ := 2 * (4 - (n / 2) % 4) + 1
      refine ⟨2 * u', ?_, ?_⟩
      · rw [paperfoldingSeq_even]; dsimp [u']
        simp only [decide_eq_true_eq]; omega
      · rw [show 2 * u' + (2 * n + 1) = 2 * (u' + n) + 1 by omega, paperfoldingSeq_odd,
          show u' + n = 2 * (4 - (n / 2) % 4 + n / 2) + 1 by dsimp [u']; omega,
          paperfoldingSeq_odd,
          show 4 - (n / 2) % 4 + n / 2 = 2 * ((4 - (n / 2) % 4 + n / 2) / 2) by omega,
          paperfoldingSeq_even]
        simp only [Bool.not_true, decide_eq_false_iff_not]; omega
  · by_cases ha : a = false
    · subst ha
      let u' : ℕ := 2 * ((2 + 4 - (n / 2) % 4) % 4)
      refine ⟨2 * u', ?_, ?_⟩
      · rw [paperfoldingSeq_even]; dsimp [u']
        simp only [decide_eq_false_iff_not]; omega
      · rw [show 2 * u' + (2 * n + 1) = 2 * (u' + n) + 1 by omega, paperfoldingSeq_odd,
          show u' + n = 2 * ((2 + 4 - (n / 2) % 4) % 4 + n / 2) + 1 by dsimp [u']; omega,
          paperfoldingSeq_odd,
          show (2 + 4 - (n / 2) % 4) % 4 + n / 2 =
            2 * (((2 + 4 - (n / 2) % 4) % 4 + n / 2) / 2) by omega,
          paperfoldingSeq_even]
        simp only [Bool.not_false, decide_eq_true_eq]; omega
    · have ha' : a = true := by cases a <;> simp_all
      subst ha'
      let u' : ℕ := (4 - n % 4) % 4
      refine ⟨2 * u', ?_, ?_⟩
      · rw [paperfoldingSeq_even]; dsimp [u']
        simp only [decide_eq_true_eq]; omega
      · rw [show 2 * u' + (2 * n + 1) = 2 * (u' + n) + 1 by omega, paperfoldingSeq_odd,
          show u' + n = 2 * ((u' + n) / 2) by dsimp [u']; omega,
          paperfoldingSeq_even]
        dsimp [u']
        simp only [Bool.not_true, decide_eq_false_iff_not]; omega

/-- **Reduced complexity of the paperfolding word at lengths 8n + 3.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+3) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 7. -/
theorem rhoRed_paperfolding_eight_mul_add_three (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 3) = 6 := by
  simpa only [show 4 * (2 * n) + 3 = 8 * n + 3 by omega] using
    rhoRed_paperfolding_four_mul_add_three (2 * n)

/-- **Reduced complexity of the paperfolding word at lengths 8n + 5.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+5) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 8. -/
theorem rhoRed_paperfolding_eight_mul_add_five (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 5) = 6 := by
  rw [rhoRed, factorSet, ← Set.range_comp]
  change (Set.range (fun i => redWord (factorList paperfoldingSeq (8 * n + 5) i))).ncard = 6
  have hrange :
      Set.range (fun i => redWord (factorList paperfoldingSeq (8 * n + 5) i)) =
        Set.range (fun p : Bool × Fin 3 => List.iterate Bool.not p.1 (4 * n + 2 + p.2.val)) := by
    ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
      · refine ⟨⟨paperfoldingSeq (2 * j), ⟨1, by omega⟩⟩, ?_⟩
        rw [red_eight_mul_add_five_even_start]
        rfl
      · rw [red_eight_mul_add_five_odd_start]
        set d1 := (decide (paperfoldingSeq (2 * j) ≠ paperfoldingSeq (j + 4 * n + 2))).toNat
        set d2 := (decide (paperfoldingSeq j ≠ !paperfoldingSeq (2 * j))).toNat
        have hd1 : d1 ≤ 1 := Bool.toNat_le _
        have hd2 : d2 ≤ 1 := Bool.toNat_le _
        refine ⟨⟨paperfoldingSeq j, ⟨d1 + d2, by omega⟩⟩, ?_⟩
        simp only [Nat.add_assoc]
    · rintro ⟨⟨a, ⟨r, hr⟩⟩, rfl⟩
      rcases r with _ | _ | _ | r
      · cases a
        · obtain ⟨t, ht1, ht2⟩ := exists_odd_pair_eight_mul_add_five n false
          refine ⟨2 * (2 * t + 1) + 1, ?_⟩
          rw [red_eight_mul_add_five_odd_start, paperfoldingSeq_odd, ht1,
            show 2 * t + 1 + 4 * n + 2 = 2 * (t + (2 * n + 1)) + 1 by omega,
            paperfoldingSeq_odd, ht2, paperfoldingSeq_even]
          simp [show (2 * t + 1) % 2 = 1 by omega]
        · refine ⟨2 * 2 + 1, ?_⟩
          have h2 : paperfoldingSeq 2 = true := by simpa using paperfoldingSeq_even 1
          rw [red_eight_mul_add_five_odd_start,
            show 2 + 4 * n + 2 = 2 * (2 * n + 2) by omega,
            paperfoldingSeq_even, paperfoldingSeq_even, h2]
          simp [show (2 * n + 2) % 2 = 0 by omega]
      · refine ⟨2 * a.toNat, ?_⟩
        rw [red_eight_mul_add_five_even_start, paperfoldingSeq_even]
        cases a <;> simp
      · cases a
        · refine ⟨2 * 0 + 1, ?_⟩
          have h0 : paperfoldingSeq 0 = false := by simpa using paperfoldingSeq_even 0
          rw [red_eight_mul_add_five_odd_start,
            show 0 + 4 * n + 2 = 2 * (2 * n + 1) by omega,
            paperfoldingSeq_even, paperfoldingSeq_even, h0]
          simp [show (2 * n + 1) % 2 = 1 by omega]
        · obtain ⟨t, ht1, ht2⟩ := exists_odd_pair_eight_mul_add_five n true
          refine ⟨2 * (2 * t + 1) + 1, ?_⟩
          rw [red_eight_mul_add_five_odd_start, paperfoldingSeq_odd, ht1,
            show 2 * t + 1 + 4 * n + 2 = 2 * (t + (2 * n + 1)) + 1 by omega,
            paperfoldingSeq_odd, ht2, paperfoldingSeq_even]
          simp [show (2 * t + 1) % 2 = 1 by omega]
      · omega
  rw [hrange, Set.ncard_range_of_injective (altWord_injective (4 * n + 2) (by omega))]
  simp [Nat.card_eq_fintype_card]

/-- **Reduced complexity of the paperfolding word at lengths 8n + 7.** Let $f$ be the regular
paperfolding sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of
length-$n$ factors of $f$. For every natural number $n$, $\rho^{\mathrm{red}}_f(8n+7) = 6$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 9. -/
theorem rhoRed_paperfolding_eight_mul_add_seven (n : ℕ) :
    rhoRed paperfoldingSeq (8 * n + 7) = 6 := by
  simpa only [show 4 * (2 * n + 1) + 3 = 8 * n + 7 by omega] using
    rhoRed_paperfolding_four_mul_add_three (2 * n + 1)

/-- **Reduced complexity of the paperfolding word.** Let $f$ be the regular paperfolding
sequence and let $\rho^{\mathrm{red}}_f(n)$ be the number of distinct reductions of length-$n$
factors of $f$. For every $n \ge 2$, $\rho^{\mathrm{red}}_f(n) = 4$ if $n \equiv 0, 1, 2, 4$ or
$6 \pmod 8$, and $\rho^{\mathrm{red}}_f(n) = 6$ if $n \equiv 3, 5$ or $7 \pmod 8$.

The bound $n \ge 2$ is needed: $\rho^{\mathrm{red}}_f(1) = 2$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 2. -/
theorem rhoRed_paperfolding_mod_eight (n : ℕ) (hn : 2 ≤ n) :
    (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 →
      rhoRed paperfoldingSeq n = 4) ∧
    (n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 →
      rhoRed paperfoldingSeq n = 6) := by
  constructor
  · rintro (h | h | h | h | h)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 8 * (n / 8) + 1 by omega]
      exact rhoRed_paperfolding_eight_mul_add_one (n / 8) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
    · rw [show n = 2 * (n / 2) by omega]
      exact rhoRed_paperfolding_two_mul (n / 2) (by omega)
  · rintro (h | h | h)
    · rw [show n = 8 * (n / 8) + 3 by omega]
      exact rhoRed_paperfolding_eight_mul_add_three (n / 8)
    · rw [show n = 8 * (n / 8) + 5 by omega]
      exact rhoRed_paperfolding_eight_mul_add_five (n / 8)
    · rw [show n = 8 * (n / 8) + 7 by omega]
      exact rhoRed_paperfolding_eight_mul_add_seven (n / 8)

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
