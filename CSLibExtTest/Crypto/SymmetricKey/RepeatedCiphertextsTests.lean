/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.RepeatedCiphertexts
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad

/-!
# Tests for the repeated-ciphertext bound

* **A single query never repeats.** An adversary making one query wins the repeated-ciphertext
  game with probability `0`, whatever the scheme.
* **The CPA term is needed, and the bound is attained.** CSLib's one-time pad on `n`-bit strings
  (`otp n`, embedded with `SymmEncScheme.ofEncScheme`) is correct and deterministic. The adversary
  that queries the same message twice wins with probability `1`. Its reduction `B` with `q = 2`
  outputs `0` with probability `1` in Experiment `0` and `1` with probability `1 - 2 ^ (-n)` in
  Experiment `1`, so `CPAadv[B] = 1 - 2 ^ (-n)` and the bound `CPAadv[B] + C(2, 2) / 2 ^ n` of
  `cpa_rarely_repeats` is exactly `1`.
* **The guessing advantage cannot stand in for `CPAadv[B]`.** A guessing advantage is at most
  `1/2`. With `cpaAdvantage`, the guessing advantage in the single-challenge experiment `cpaGame`,
  or with the guessing advantage in the multi-challenge experiment `lrCpaExp`, in place of
  `CPAadv[B]`, the bound fails for the one-time pad for every `n ≥ 2` and every adversary: the
  adversary that queries one message twice repeats with probability `1 > 1/2 + C(2, 2) / 2 ^ n`.
* **Correctness is needed.** A scheme that encrypts every message to `0ⁿ` is not correct, gives
  every multi-challenge left-or-right CPA adversary advantage `0`, and the same adversary wins
  against it with probability `1`, which exceeds `0 + C(2, 2) / 2 ^ n` for `n > 0`.
* **Query bounds.** The reductions make at most as many queries as the adversary.
-/

namespace Cslib.Crypto.FrameworkTests.RepeatedCiphertexts

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy

/-! ## A single query never repeats -/

-- Query `m` once.
private noncomputable def once {M C : Type*} (m : M) : RepeatAdversary M C Unit where
  coins := PMF.pure ()
  run _ := .liftBind m fun _ => .pure ()

example {M K C : Type*} [DecidableEq C] (S : SymmEncScheme M K C) (m : M) :
    winProb (repeatGame S (once (C := C) m)) = 0 := by
  have h : repeatGame S (once (C := C) m) = PMF.pure false := by
    simp only [repeatGame, once, PMF.pure_bind, OracleComp.evalLog_liftBind,
      OracleComp.evalLog_pure, PMF.pure_map, PMF.map_bind]
    simp
  rw [h, winProb_pure]
  rfl

/-! ## The one-time pad -/

private noncomputable abbrev pad (n : ℕ) : SymmEncScheme (BitVec n) (BitVec n) (BitVec n) :=
  SymmEncScheme.ofEncScheme (otp n)

private theorem pad_correct (n : ℕ) : (pad n).Correct := SymmEncScheme.correct_ofEncScheme _

-- Query `m` twice.
private noncomputable def twice {M C : Type*} (m : M) : RepeatAdversary M C Unit where
  coins := PMF.pure ()
  run _ := .liftBind m fun _ => .liftBind m fun _ => .pure ()

private theorem twice_queryBounded {M C : Type*} (m : M) : (twice (C := C) m).QueryBounded 2 :=
  fun _ _ _ => trivial

-- The adversary obtains two equal ciphertexts with probability `1`.
private theorem winProb_repeatGame_pad (n : ℕ) (m : BitVec n) :
    winProb (repeatGame (pad n) (twice m)) = 1 := by
  have h : repeatGame (pad n) (twice m) = PMF.pure true := by
    simp only [repeatGame, twice, PMF.pure_bind]
    have hk (k : BitVec n) : (pad n).enc k = fun x => PMF.pure (k ^^^ x) := rfl
    simp only [hk, OracleComp.evalLog_pure_comp, PMF.pure_map]
    simp [OracleComp.queries]
  rw [h, winProb_pure]
  rfl

-- So the multi-challenge advantage of the reduction is at least `1 - 2 ^ (-n)`.
example (n : ℕ) (m : BitVec n) :
    1 - 1 / 2 ^ n ≤ advantage (lrCpaExp (pad n) ((twice m).toLRCPA 2) false)
      (lrCpaExp (pad n) ((twice m).toLRCPA 2) true) := by
  have h := cpa_rarely_repeats.1 (pad n) (pad_correct n) (twice m) 2 (twice_queryBounded m)
  rw [winProb_repeatGame_pad, Nat.choose_self, Nat.cast_one] at h
  linarith

-- The run of the reduction against the one-time pad with the right messages: the answers are
-- `k ^^^ ρ 0` and `k ^^^ ρ 1`.
private theorem lrCpaExp_pad_true (n : ℕ) (m : BitVec n) :
    lrCpaExp (pad n) ((twice m).toLRCPA 2) true =
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → BitVec n)).map
        fun f => decide (f 0 ≠ f 1) := by
  simp only [lrCpaExp, RepeatAdversary.toLRCPA, twice, PMF.pure_bind, PMF.bind_map]
  have hk (k : BitVec n) :
      (fun x : BitVec n × BitVec n => (pad n).enc k (pick x true)) =
        fun x => PMF.pure (k ^^^ x.2) := rfl
  simp only [hk, OracleComp.evalPMF_pure_comp]
  have hrun (k : BitVec n) (f : Fin 2 → BitVec n) :
      OracleComp.run (fun x : BitVec n × BitVec n => k ^^^ x.2)
        (RepeatAdversary.pairRun (fun j => if h : j < 2 then f ⟨j, h⟩ else default) 0 []
          ((.liftBind m fun _ => .liftBind m fun _ => .pure ()) :
            OracleComp (BitVec n) (BitVec n) Unit)) = decide (f 0 ≠ f 1) := by
    change decide [k ^^^ f 0, k ^^^ f 1].Nodup = decide (f 0 ≠ f 1)
    simp
  simp only [Function.comp_def, hrun]
  rw [← PMF.bind_pure_comp, PMF.bind_const]
  rfl

-- In Experiment `1` the reduction outputs `1` unless its two uniform messages are equal.
private theorem winProb_lrCpaExp_pad_true (n : ℕ) (m : BitVec n) :
    winProb (lrCpaExp (pad n) ((twice m).toLRCPA 2) true) = 1 - 1 / 2 ^ n := by
  rw [lrCpaExp_pad_true, winProb_map_uniform]
  have hcard : (Finset.univ.filter fun f : Fin 2 → BitVec n => decide (f 0 ≠ f 1) = true).card =
      2 ^ n * 2 ^ n - 2 ^ n := by
    rw [← FinEnum.card_bitVec n, FinEnum.card_eq_fintypeCard, ← Finset.card_univ,
      ← Finset.offDiag_card]
    refine Finset.card_bij (fun f _ => (f 0, f 1)) (fun f hf => ?_) (fun f _ g _ hfg => ?_)
      (fun p hp => ⟨![p.1, p.2], ?_, ?_⟩)
    · simpa using hf
    · simp only [Prod.mk.injEq] at hfg
      funext i
      fin_cases i
      · exact hfg.1
      · exact hfg.2
    · simpa using hp
    · simp
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  have hN : (Fintype.card (BitVec n) : ℝ) = 2 ^ n := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  have hle : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  rw [Nat.cast_sub hle, Nat.cast_pow (Fintype.card _), hN]
  push_cast
  field_simp

-- In Experiment `0` the reduction always outputs `0`.
private theorem winProb_lrCpaExp_pad_false (n : ℕ) (m : BitVec n) :
    winProb (lrCpaExp (pad n) ((twice m).toLRCPA 2) false) = 0 := by
  have h := RepeatAdversary.repeatGame_eq_map (pad n) (twice m) 2
  have h1 := winProb_repeatGame_pad n m
  rw [h, winProb, PMF.map_apply, tsum_fintype, Fintype.sum_bool] at h1
  simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, zero_add] at h1
  have h2 := toReal_apply_false (lrCpaExp (pad n) ((twice m).toLRCPA 2) false)
  linarith

-- The reduction's advantage is `1 - 2 ^ (-n)`, and the bound is `1`, the winning probability.
example (n : ℕ) (m : BitVec n) :
    advantage (lrCpaExp (pad n) ((twice m).toLRCPA 2) false)
        (lrCpaExp (pad n) ((twice m).toLRCPA 2) true) = 1 - 1 / 2 ^ n ∧
      advantage (lrCpaExp (pad n) ((twice m).toLRCPA 2) false)
          (lrCpaExp (pad n) ((twice m).toLRCPA 2) true) + (Nat.choose 2 2 : ℝ) / 2 ^ n =
        winProb (repeatGame (pad n) (twice m)) := by
  have hadv : advantage (lrCpaExp (pad n) ((twice m).toLRCPA 2) false)
      (lrCpaExp (pad n) ((twice m).toLRCPA 2) true) = 1 - 1 / 2 ^ n := by
    rw [advantage, winProb_lrCpaExp_pad_false, winProb_lrCpaExp_pad_true, zero_sub, abs_neg,
      abs_of_nonneg]
    rw [sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  refine ⟨hadv, ?_⟩
  rw [hadv, winProb_repeatGame_pad, Nat.choose_self, Nat.cast_one]
  ring

-- The hybrid reduction with two hybrids has a quarter of that advantage.
example (n : ℕ) (m : BitVec n) :
    cpaAdvantage (pad n) (((twice m).toLRCPA 2).toCPA 2) = (1 - 1 / 2 ^ n) / 4 := by
  have h := LRCPAAdversary.advantage_lrCpaExp_eq (pad n)
    (RepeatAdversary.toLRCPA_queryBounded (twice_queryBounded m)) (t := 2) le_rfl
  rw [advantage, winProb_lrCpaExp_pad_false, winProb_lrCpaExp_pad_true, zero_sub, abs_neg,
    abs_of_nonneg] at h
  · push_cast at h
    linarith
  · rw [sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)

/-! ## The guessing advantage cannot stand in for `CPAadv[B]` -/

-- `2 ^ (-n) < 1/2` for `n ≥ 2`.
private theorem inv_two_pow_lt_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / 2 ^ n < 1 / 2 := by
  have h : (4 : ℝ) ≤ 2 ^ n :=
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

-- In the single-challenge experiment: for every CPA adversary `H`.
example {n : ℕ} (hn : 2 ≤ n) (m : BitVec n) {R : Type*}
    (H : CPAAdversary (BitVec n) (BitVec n) R) :
    cpaAdvantage (pad n) H + (Nat.choose 2 2 : ℝ) / 2 ^ n <
      winProb (repeatGame (pad n) (twice m)) := by
  rw [winProb_repeatGame_pad, Nat.choose_self, Nat.cast_one]
  have h : cpaAdvantage (pad n) H ≤ 1 / 2 := guessAdvantage_le_half _
  linarith [inv_two_pow_lt_half hn]

-- In the multi-challenge experiment: for every multi-challenge adversary `B`.
example {n : ℕ} (hn : 2 ≤ n) (m : BitVec n) {R : Type*}
    (B : LRCPAAdversary (BitVec n) (BitVec n) R) :
    guessAdvantage (bitGame (lrCpaExp (pad n) B)) + (Nat.choose 2 2 : ℝ) / 2 ^ n <
      winProb (repeatGame (pad n) (twice m)) := by
  rw [winProb_repeatGame_pad, Nat.choose_self, Nat.cast_one]
  linarith [guessAdvantage_le_half (bitGame (lrCpaExp (pad n) B)), inv_two_pow_lt_half hn]

/-! ## Correctness is needed -/

-- Every message is encrypted to `0ⁿ`, and decryption always fails.
private noncomputable def constScheme (n : ℕ) : SymmEncScheme (BitVec n) Unit (BitVec n) where
  gen := PMF.pure ()
  enc _ _ := PMF.pure 0
  dec _ _ := none

example (n : ℕ) : ¬ (constScheme n).Correct := fun h => by
  simpa [constScheme] using h () (by simp [constScheme]) 0 0 (by simp [constScheme])

-- Every multi-challenge left-or-right CPA adversary has advantage `0` against it.
private theorem advantage_constScheme {n : ℕ} {R : Type*} (B : LRCPAAdversary (BitVec n)
    (BitVec n) R) : advantage (lrCpaExp (constScheme n) B false) (lrCpaExp (constScheme n) B true) =
      0 := by
  have h : lrCpaExp (constScheme n) B false = lrCpaExp (constScheme n) B true := rfl
  rw [h, advantage_self]

-- The adversary querying one message twice still wins with probability `1`.
private theorem winProb_repeatGame_constScheme (n : ℕ) (m : BitVec n) :
    winProb (repeatGame (constScheme n) (twice m)) = 1 := by
  have h : repeatGame (constScheme n) (twice m) = PMF.pure true := by
    simp only [repeatGame, twice, PMF.pure_bind]
    have hk : (constScheme n).enc () = fun _ => PMF.pure 0 := rfl
    simp only [hk, OracleComp.evalLog_pure_comp, PMF.pure_map]
    simp [OracleComp.queries]
  rw [h, winProb_pure]
  rfl

-- So the bound of `cpa_rarely_repeats` fails without correctness, for every `n > 0`.
example (n : ℕ) (hn : 0 < n) (m : BitVec n) :
    advantage (lrCpaExp (constScheme n) ((twice m).toLRCPA 2) false)
        (lrCpaExp (constScheme n) ((twice m).toLRCPA 2) true) + (Nat.choose 2 2 : ℝ) / 2 ^ n <
      winProb (repeatGame (constScheme n) (twice m)) := by
  rw [advantage_constScheme, winProb_repeatGame_constScheme, Nat.choose_self, Nat.cast_one,
    zero_add, div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) hn.ne'

/-! ## Query bounds -/

example (n : ℕ) (m : BitVec n) : ((twice (C := BitVec n) m).toLRCPA 2).QueryBounded 2 :=
  RepeatAdversary.toLRCPA_queryBounded (twice_queryBounded m)

example (n : ℕ) (m : BitVec n) :
    (((twice (C := BitVec n) m).toLRCPA 2).toCPA 3).QueryBounded 2 :=
  LRCPAAdversary.toCPA_queryBounded (RepeatAdversary.toLRCPA_queryBounded (twice_queryBounded m))
    3

end Cslib.Crypto.FrameworkTests.RepeatedCiphertexts
