/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.MultiChallengeCPA
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad

/-!
# Tests for multi-challenge CPA security from single-challenge security

* **The bound is attained, and the factor `Q` is needed.** For CSLib's one-time pad on `n`-bit
  strings (`otp n`, embedded with `SymmEncScheme.ofEncScheme`) and two distinct messages `m`, `m'`,
  the adversary that queries `(m, m)`, then `(m, m')`, and outputs whether the two ciphertexts
  differ always guesses the bit: its guessing advantage in the multi-challenge experiment is `1/2`.
  Its hybrid reduction with two hybrids outputs `1` with probability `0` when the challenge bit is
  `0` and `1/2` when it is `1`, computed from the hybrids, so its guessing advantage in `cpaGame`
  is `1/4`. The bound `2 · 1/4` of `multi_challenge_cpa_of_single_challenge` is attained, and it
  fails with the factor `1` in place of `Q = 2`.
* **Both sides take one normalization.** The distinguishing advantage of that adversary is `1`,
  which exceeds `2` times the reduction's guessing advantage, while it is exactly `2` times the
  reduction's distinguishing advantage.
* **No queries.** An adversary making no queries has guessing advantage `0`.
* **The asymptotic hypotheses can hold, and the theorem transfers attacks.** A family of schemes
  whose ciphertexts do not depend on the message is polynomial-query CPA secure, so it is
  multi-challenge secure against polynomial-query adversaries. For the one-time pads on `n + 1`
  bits, the adversaries above form an admissible family with constant guessing advantage `1/2`, so
  the pads are not polynomial-query CPA secure.
-/

namespace Cslib.Crypto.FrameworkTests.MultiChallengeCPA

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-! ## The one-time pad and a two-query adversary -/

private noncomputable abbrev pad (n : ℕ) : SymmEncScheme (BitVec n) (BitVec n) (BitVec n) :=
  SymmEncScheme.ofEncScheme (otp n)

private theorem pad_enc (n : ℕ) (k : BitVec n) : (pad n).enc k = fun x => PMF.pure (k ^^^ x) :=
  rfl

-- Query `(m, m)`, then `(m, m')`, and output whether the two ciphertexts differ.
private noncomputable def differ {M C : Type*} [DecidableEq C] (m m' : M) :
    LRCPAAdversary M C Unit where
  coins := PMF.pure ()
  run _ := .liftBind (m, m) fun c₁ => .liftBind (m, m') fun c₂ => .pure (decide (c₁ ≠ c₂))

private theorem differ_queryBounded {M C : Type*} [DecidableEq C] (m m' : M) :
    (differ (C := C) m m').QueryBounded 2 :=
  fun _ _ _ => trivial

-- In hybrid `s` the second query is answered with its right message `m'` iff `1 < s`, and the
-- adversary outputs `1` exactly then.
private theorem hybridExp_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') (s : ℕ) :
    LRCPAAdversary.hybridExp (pad n) (differ m m') s = PMF.pure (decide (1 < s)) := by
  have hrun (k : BitVec n) :
      OracleComp.run (fun x => k ^^^ x)
        (LRCPAAdversary.hybridQueries s 0 ((differ (C := BitVec n) m m').run ())) =
        decide (1 < s) := by
    simp only [differ, LRCPAAdversary.hybridQueries, OracleComp.run, ite_self, ne_eq,
      BitVec.xor_right_inj]
    by_cases hs : 1 < s
    · simp [hs, h]
    · simp [hs]
  simp only [LRCPAAdversary.hybridExp, pad_enc, OracleComp.evalPMF_pure_comp]
  simp only [differ, PMF.pure_bind] at hrun ⊢
  simp only [hrun, PMF.bind_const]

-- In Experiment `b` the adversary outputs `b`.
private theorem lrCpaExp_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') (b : Bool) :
    lrCpaExp (pad n) (differ m m') b = PMF.pure b := by
  cases b
  · rw [← LRCPAAdversary.hybridExp_zero, hybridExp_differ n h]
    rfl
  · rw [← LRCPAAdversary.hybridExp_of_queryBounded (pad n) (differ_queryBounded m m') le_rfl,
      hybridExp_differ n h]
    rfl

-- So its distinguishing advantage is `1`, and its guessing advantage `1/2`.
private theorem advantage_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    advantage (lrCpaExp (pad n) (differ m m') false) (lrCpaExp (pad n) (differ m m') true) = 1 := by
  simp [advantage, lrCpaExp_differ n h]

private theorem guessAdvantage_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    guessAdvantage (bitGame (lrCpaExp (pad n) (differ m m'))) = 1 / 2 := by
  rw [guessAdvantage_bitGame, advantage_comm, advantage_differ n h]

-- In Experiment `b` of `cpaGame`, the reduction runs hybrid `i + b` for its uniform index `i < 2`.
private theorem cpaExp_toCPA_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') (b : Bool) :
    cpaExp (pad n) ((differ m m').toCPA 2) b =
      (U (Fin 2)).map fun i : Fin 2 => decide (1 < if b then (i : ℕ) + 1 else i) := by
  rw [LRCPAAdversary.cpaExp_toCPA]
  simp only [hybridExp_differ n h]
  rfl

private theorem winProb_cpaExp_toCPA_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    winProb (cpaExp (pad n) ((differ m m').toCPA 2) true) = 1 / 2 ∧
      winProb (cpaExp (pad n) ((differ m m').toCPA 2) false) = 0 := by
  rw [cpaExp_toCPA_differ n h, cpaExp_toCPA_differ n h, winProb_map_uniform, winProb_map_uniform]
  have h1 : (Finset.univ.filter fun i : Fin 2 =>
      decide (1 < if true = true then (i : ℕ) + 1 else i) = true).card = 1 := by decide
  have h0 : (Finset.univ.filter fun i : Fin 2 =>
      decide (1 < if false = true then (i : ℕ) + 1 else i) = true).card = 0 := by decide
  rw [h1, h0, Fintype.card_fin]
  norm_num

-- The reduction's guessing advantage is `1/4`.
private theorem guessAdvantage_cpaGame_toCPA_differ (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    guessAdvantage (cpaGame (pad n) ((differ m m').toCPA 2)) = 1 / 4 := by
  obtain ⟨h1, h0⟩ := winProb_cpaExp_toCPA_differ n h
  rw [cpaGame, guessAdvantage_bitGame, advantage, h1, h0]
  norm_num

-- The bound of the theorem, for `Q = 2`.
example (n : ℕ) (m m' : BitVec n) :
    guessAdvantage (bitGame (lrCpaExp (pad n) (differ m m'))) ≤
      (2 : ℕ) * guessAdvantage (cpaGame (pad n) ((differ m m').toCPA 2)) :=
  multi_challenge_cpa_of_single_challenge.1 (pad n) (differ m m') 2 (differ_queryBounded m m')

-- It is attained: `1/2 = 2 · 1/4`.
example (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    guessAdvantage (bitGame (lrCpaExp (pad n) (differ m m'))) =
      (2 : ℕ) * guessAdvantage (cpaGame (pad n) ((differ m m').toCPA 2)) := by
  rw [guessAdvantage_differ n h, guessAdvantage_cpaGame_toCPA_differ n h]
  norm_num

-- With the factor `1` in place of `Q = 2`, it fails.
example (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    1 * guessAdvantage (cpaGame (pad n) ((differ m m').toCPA 2)) <
      guessAdvantage (bitGame (lrCpaExp (pad n) (differ m m'))) := by
  rw [guessAdvantage_differ n h, guessAdvantage_cpaGame_toCPA_differ n h]
  norm_num

/-! ## Both sides take one normalization -/

-- The distinguishing advantage `1` exceeds `Q = 2` times the reduction's guessing advantage.
example (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    (2 : ℕ) * guessAdvantage (cpaGame (pad n) ((differ m m').toCPA 2)) <
      advantage (lrCpaExp (pad n) (differ m m') false) (lrCpaExp (pad n) (differ m m') true) := by
  rw [advantage_differ n h, guessAdvantage_cpaGame_toCPA_differ n h]
  norm_num

-- It is exactly `Q = 2` times the reduction's distinguishing advantage, the form of Bellare et al.
example (n : ℕ) {m m' : BitVec n} (h : m ≠ m') :
    advantage (lrCpaExp (pad n) (differ m m') false) (lrCpaExp (pad n) (differ m m') true) =
      (2 : ℕ) * advantage (cpaExp (pad n) ((differ m m').toCPA 2) true)
        (cpaExp (pad n) ((differ m m').toCPA 2) false) := by
  obtain ⟨h1, h0⟩ := winProb_cpaExp_toCPA_differ n h
  rw [advantage_differ n h, advantage, h1, h0]
  norm_num

/-! ## No queries -/

-- Output `true` without querying.
private noncomputable def silent {M C : Type*} : LRCPAAdversary M C Unit where
  coins := PMF.pure ()
  run _ := .pure true

example {M K C : Type*} (S : SymmEncScheme M K C) :
    guessAdvantage (bitGame (lrCpaExp S (silent (M := M) (C := C)))) = 0 := by
  have h0 : (silent (M := M) (C := C)).QueryBounded 0 := fun _ => trivial
  rw [guessAdvantage_bitGame, LRCPAAdversary.lrCpaExp_false_eq_true_of_queryBounded_zero S h0,
    advantage_self, zero_div]

/-! ## The asymptotic statement -/

-- Every message is encrypted to `0`, and decryption always fails.
private noncomputable def constScheme (n : ℕ) : SymmEncScheme (BitVec n) Unit (BitVec n) where
  gen := PMF.pure ()
  enc _ _ := PMF.pure 0
  dec _ _ := none

-- Its ciphertexts do not depend on the message, so every CPA adversary has advantage `0`.
private theorem polyQueryCPASecure_constScheme (R : ℕ → Type*) [∀ n, Nonempty (R n)] :
    PolyQueryCPASecure constScheme R := fun A _ =>
  negligibleAdv_zero.mono fun n => le_of_eq (by
    change cpaAdvantage (constScheme n) (A n) = 0
    rw [cpaAdvantage_eq,
      show cpaExp (constScheme n) (A n) true = cpaExp (constScheme n) (A n) false from rfl,
      advantage_self, zero_div])

-- So the hypotheses of the polynomial-query instance hold, and it is multi-challenge secure.
example : AsymptoticallySecure (Adv := fun n => LRCPAAdversary (BitVec n) (BitVec n) Unit)
    (fun n B => guessAdvantage (bitGame (lrCpaExp (constScheme n) B)))
    (PolyQueryBounded fun _ q B => B.QueryBounded q) :=
  asymptoticallySecure_lrCpaExp_of_polyQueryCPASecure constScheme
    (polyQueryCPASecure_constScheme _)

-- `0` and `1` are distinct messages of `n + 1` bits.
private theorem zero_ne_one_bitVec (n : ℕ) : (0 : BitVec (n + 1)) ≠ 1 := by
  intro h
  have := congrArg BitVec.toNat h
  simp at this

-- The one-time pads on `n + 1` bits are not polynomial-query CPA secure: the adversaries
-- `differ 0 1` make two queries and have guessing advantage `1/2` in the multi-challenge
-- experiment, which is not negligible.
example : ¬ PolyQueryCPASecure (fun n => pad (n + 1)) fun _ => Unit × ℕ := by
  intro hsec
  have h := asymptoticallySecure_lrCpaExp_of_polyQueryCPASecure (R := fun _ => Unit)
    (fun n => pad (n + 1)) hsec (fun n => differ (C := BitVec (n + 1)) 0 1)
    ⟨2, fun n => by simpa using differ_queryBounded (C := BitVec (n + 1)) (0 : BitVec (n + 1)) 1⟩
  simp only [guessAdvantage_differ _ (zero_ne_one_bitVec _)] at h
  exact not_negligibleAdv_const (by norm_num) h

end Cslib.Crypto.FrameworkTests.MultiChallengeCPA
