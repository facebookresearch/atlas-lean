/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.BitEncodingLaws
public import MathlibExt.InformationTheory.PrefixFree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.PNat.Basic

/-!
# Elias omega coding

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). L. Allison, A. Konagurthu and D. Schmidt, *On Universal Codes for
Integers: Wallace Tree, Elias Omega and Variations*, arXiv:1906.05004v1 (June 12, 2019),
§II.B, describes recursive binary length sections in an equal-length variant that encodes one
by a one bit. The terminal-zero convention, formal statements and proofs here are this
formalization’s own. <https://arxiv.org/pdf/1906.05004>
-/

@[expose] public section

namespace MathlibExt.InformationTheory.EliasOmega

/-- **Integer blocks in the Elias omega code.** For $n\ge2$, append the binary representation of
$n$ to the blocks for $\lfloor\log_2 n\rfloor$; for $n=1$ there are no blocks, with the same
empty-list convention at $n=0$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). The definition and the zero-input convention here are this
formalization’s own. -/
def blocks (n : ℕ) : List Bool :=
  if _h : 2 ≤ n then blocks (Nat.log 2 n) ++ true :: Nat.toBitsBE (Nat.log 2 n) n else []
termination_by n
decreasing_by exact Nat.log_lt_self _ (by omega)

/-- **Elias omega code.** The codeword of a positive integer consists of its recursively
length-prefixed binary blocks followed by a zero bit. In particular, $1$ is encoded by the
single zero bit.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). The positive-integer encoder defined here is this formalization’s
own. -/
def encode (n : ℕ+) : List Bool := blocks n ++ [false]

private inductive Reads : ℕ → List Bool → ℕ → List Bool → Prop where
  | stop (k tail) : Reads k (false :: tail) k tail
  | step {k b tail n rest} (hb : b.length = k) (h : Reads (2^k + Nat.ofBitsBE b) tail n rest) :
      Reads k (true :: (b ++ tail)) n rest

private theorem Reads.unique {k v n s} (a : Reads k v n s) :
    ∀ {w m t}, Reads k w m t → v = w → n = m := by
  induction a with
  | stop =>
    intro w m t b he
    cases b <;> simp_all
  | @step k bits tail n s hbits h ih =>
    intro w m t b he
    cases b with
    | stop => simp at he
    | step hb h' =>
      obtain ⟨h₁, h₂⟩ := List.append_inj (List.cons.inj he).2 (hbits.trans hb.symm)
      subst h₁
      exact ih h' h₂

private theorem parse_blocks (k : ℕ) (hk : k ≠ 0) {tail n s} (h : Reads k tail n s) :
    Reads 1 (blocks k ++ tail) n s := by
  induction k using Nat.strong_induction_on generalizing tail with
  | ind k ih =>
    rw [blocks]
    split_ifs with hk'
    · let j := Nat.log 2 k
      have hj : 0 < j := Nat.log_pos (by decide) hk'
      have hlo : 2 ^ j ≤ k := Nat.pow_log_le_self 2 hk
      have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
      rw [pow_succ] at hhi
      have hk'' : 2 ^ j + Nat.ofBitsBE (Nat.toBitsBE j k) = k := by
        rw [Nat.ofBitsBE_toBitsBE, Nat.mod_eq_sub_mod hlo,
          Nat.mod_eq_of_lt (by dsimp [j] at *; omega)]
        omega
      rw [List.append_assoc]
      apply ih j (Nat.log_lt_self _ hk) hj.ne'
      apply Reads.step (Nat.length_toBitsBE j k)
      rwa [hk'']
    · have : k = 1 := by omega
      simpa [this] using h

/-- **Prefix-freeness of Elias omega coding.** No positive integer's codeword is a prefix of the
codeword of a different positive integer.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). The statement and proof of prefix-freeness here are this
formalization’s own. -/
theorem prefixFree : IsPrefixFree encode := by
  rintro a b hne ⟨extra, he⟩
  have ha := parse_blocks a a.ne_zero (Reads.stop (a : ℕ) extra)
  have hb := parse_blocks b b.ne_zero (Reads.stop (b : ℕ) [])
  have hs : blocks a ++ false :: extra = blocks b ++ [false] := by simpa [encode] using he
  exact hne (Subtype.ext (ha.unique hb hs))

private theorem blocks_length_linear (n : ℕ) : (blocks n).length ≤ 3 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [blocks]
    split_ifs with h
    · have hl := ih (Nat.log 2 n) (Nat.log_lt_self _ (by omega))
      have hk : 2 * Nat.log 2 n ≤ 2 ^ Nat.log 2 n := by
        cases Nat.log 2 n with
        | zero => decide
        | succ j => rw [pow_succ]; have := Nat.lt_two_pow_self (n := j); omega
      have hh := hk.trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      simp only [List.length_append, List.length_cons, Nat.length_toBitsBE]
      omega
    · simp

/-- **Length overhead of Elias omega coding.** As $n$ tends to infinity, its codeword length
is $\log_2 n+O(\log_2\log_2 n)$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). The statement and proof of the asymptotic length bound here are this
formalization’s own. -/
theorem length_sub_log_isBigO :
    (fun n : ℕ+ ↦ ((encode n).length : ℝ) - Real.logb 2 n) =O[Filter.atTop]
      (fun n : ℕ+ ↦ Real.logb 2 (Real.logb 2 n)) := by
  apply Asymptotics.IsBigO.of_bound 7
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ+)] with n hn
  let k := Nat.log 2 n
  let j := Nat.log 2 k
  have hn' : 4 ≤ (n : ℕ) := hn
  have hk : 2 ≤ k := (Nat.le_log_iff_pow_le (by decide) n.ne_zero).2 hn'
  have hj : 1 ≤ j := Nat.log_pos (by decide) hk
  have hlen : (encode n).length = (blocks j).length + (j + 1) + (k + 1) + 1 := by
    simp only [encode, List.length_append, List.length_singleton]
    rw [blocks, dite_eq_left (by omega : 2 ≤ (n : ℕ))]
    change (blocks k ++ true :: Nat.toBitsBE k n).length + 1 = _
    rw [blocks.eq_1 k, dite_eq_left hk]
    simp [j, Nat.length_toBitsBE]
    omega
  have hlo : (k : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb ..
  have hhi : Real.logb 2 n < (k : ℝ) + 1 := by
    simpa [k, ← Real.natFloor_logb_natCast] using (Nat.lt_floor_add_one (Real.logb 2 (n : ℝ)))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj' : (j : ℝ) ≤ Real.logb 2 (Real.logb 2 n) :=
    (Real.natLog_le_logb k 2).trans ((Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      hk' (hk'.trans_le hlo)).2 hlo)
  have hl : ((blocks j).length : ℝ) ≤ 3 * j := by exact_mod_cast blocks_length_linear j
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hlen]
  push_cast
  have := Nat.cast_nonneg (α := ℝ) (blocks j).length
  have := Nat.cast_nonneg (α := ℝ) j
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

end MathlibExt.InformationTheory.EliasOmega
