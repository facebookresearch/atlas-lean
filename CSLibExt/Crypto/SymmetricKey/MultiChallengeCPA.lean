/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.RepeatedCiphertexts

/-!
# Multi-challenge left-or-right CPA security from single-challenge security

Bellare, Desai, Jokipii and Rogaway (Theorem 4 of the full version, "FTG-ATK ⇒ LOR-ATK") show that
a private-key encryption scheme that is secure against adversaries with one left-or-right challenge
and an encryption oracle (find-then-guess security) is secure against adversaries making `Q`
adaptive left-or-right queries, all answered under one bit (left-or-right security), with the
advantage multiplied by at most `Q`. Their reduction picks an index uniformly, submits the query of
that number as its challenge, and answers the other queries with its encryption oracle. This file
states the result for the multi-challenge experiment `lrCpaExp` (Boneh and Shoup's Attack Game 5.2),
its adversaries `LRCPAAdversary` and the hybrid reduction `LRCPAAdversary.toCPA` of
`CSLibExt.Crypto.SymmetricKey.RepeatedCiphertexts`, with the single-challenge experiment the CPA
indistinguishability experiment `cpaGame`.

* `LRCPAAdversary.guessAdvantage_bitGame_lrCpaExp_eq`: for a scheme whose message type has a default
  element, `t ≥ 1` and an adversary `B` making at most `q ≤ t` queries along every path, the
  guessing advantage `|Pr[b̂ = b] - 1/2|` of `B` in the multi-challenge experiment with a uniform
  bit `b` (`bitGame (lrCpaExp S B)`) is exactly `t` times the guessing advantage of `B.toCPA t` in
  `cpaGame`, its `cpaAdvantage`. This is the hybrid step: in Experiment `b` of `cpaGame` the
  reduction runs the hybrid in which the queries numbered below `i + b` are answered with their
  right messages and the others with their left ones, for its uniform index `i < t`
  (`LRCPAAdversary.advantage_lrCpaExp_eq`, by `advantage_hybrid_uniform`).
* `asymptoticallySecure_lrCpaExp`: for families of such schemes and classes of admissible adversary
  families given as parameters, if every admissible family `B` of multi-challenge adversaries has a
  polynomial `p` such that `B n` makes at most `p n` queries along every path and the family of
  hybrid reductions `n ↦ (B n).toCPA (p n + 1)` is admissible, then CPA security against the
  admissible CPA adversaries (`AsymptoticallySecure` for the guessing advantage in `cpaGame`)
  implies security against the admissible multi-challenge adversaries. The admissible classes are
  parameters, as in `CSLibExt.Crypto.Framework.Asymptotic`, which has no model of efficient
  computation; `asymptoticallySecure_lrCpaExp_of_polyQueryCPASecure` is the instance for adversaries
  with coins in nonempty types making polynomially many queries (`PolyQueryCPASecure`), whose
  hypothesis on the reduction holds.
* `multi_challenge_cpa_of_single_challenge`: both statements, the first with `t = Q`.

Both experiments here are measured by their guessing advantages, so the factor between them is
`Q`, as in Bellare et al., who measure both by `Pr[W₁] - Pr[W₀]`, for the events `W_b` that the
adversary outputs `1` when the bit is `b`. The distinguishing advantage `|Pr[W₀] - Pr[W₁]|` is
twice the guessing advantage (`guessAdvantage_bitGame`), so the factor between the distinguishing
multi-challenge advantage and `cpaAdvantage` is `2 Q`. Messages are elements of a type, so the
requirement that the two messages of a query have the same length is met when all messages have
the same length. The concrete bound takes `Q ≥ 1`, as the reduction draws an index
below `Q`; an adversary making no queries has advantage `0`, as its two experiments coincide
(`LRCPAAdversary.lrCpaExp_false_eq_true_of_queryBounded_zero`).

The framework has no cost model. The running time of `B.toCPA t`, that of `B` plus drawing an
index below `t`, is recorded by its explicit construction, not by a hypothesis.

## References

* M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A concrete security treatment of symmetric
  encryption*, Proceedings of the 38th Annual IEEE Symposium on Foundations of Computer Science
  (FOCS), 1997; full version, Section 2 (Definitions 1 and 3) and Section 3 (Theorem 4 and its
  proof).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 5.2 (Theorem 5.1 and its proof), Section 5.3 (Attack Game 5.2) and Exercise 5.3.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u₁ u₂ u₃ u₄

variable {M K C R : Type*}

namespace LRCPAAdversary

-- The hybrid step for the guessing advantages: for an adversary making at most `q ≤ t` queries,
-- its guessing advantage in the multi-challenge experiment with a uniform bit is exactly `t` times
-- that of the hybrid reduction `B.toCPA t` in `cpaGame`.
theorem guessAdvantage_bitGame_lrCpaExp_eq [Inhabited M] (S : SymmEncScheme M K C)
    {B : LRCPAAdversary M C R} {q : ℕ} (hB : B.QueryBounded q) {t : ℕ} [NeZero t] (hqt : q ≤ t) :
    guessAdvantage (bitGame (lrCpaExp S B)) = t * guessAdvantage (cpaGame S (B.toCPA t)) := by
  rw [guessAdvantage_bitGame, advantage_comm, advantage_lrCpaExp_eq S hB hqt, cpaAdvantage]
  ring

-- An adversary making no queries sees nothing of the bit: its two experiments coincide.
theorem lrCpaExp_false_eq_true_of_queryBounded_zero (S : SymmEncScheme M K C)
    {B : LRCPAAdversary M C R} (hB : B.QueryBounded 0) :
    lrCpaExp S B false = lrCpaExp S B true := by
  rw [← hybridExp_zero, hybridExp_of_queryBounded S hB le_rfl]

end LRCPAAdversary

-- A polynomial with natural coefficients is eventually below a power of its argument.
private theorem exists_eval_le_pow (p : Polynomial ℕ) :
    ∃ N d : ℕ, ∀ n, N ≤ n → ((p.eval n : ℕ) : ℝ) ≤ (n : ℝ) ^ d := by
  refine ⟨max 1 (p.eval 1), p.natDegree + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnp : p.eval 1 ≤ n := le_of_max_le_right hn
  have key : p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have h : p.eval n ≤ n ^ (p.natDegree + 1) :=
    key.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hnp)
  exact_mod_cast h

-- The asymptotic statement, for admissible classes of adversaries given as parameters.
theorem asymptoticallySecure_lrCpaExp {M K C R : ℕ → Type*} [∀ n, Inhabited (M n)]
    (S : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))
    (AdmLR : ((n : ℕ) → LRCPAAdversary (M n) (C n) (R n)) → Prop)
    (AdmCPA : ((n : ℕ) → CPAAdversary (M n) (C n) (R n × ℕ)) → Prop)
    (hred : ∀ B, AdmLR B → ∃ p : Polynomial ℕ, (∀ n, (B n).QueryBounded (p.eval n)) ∧
      AdmCPA fun n => (B n).toCPA (p.eval n + 1))
    (hsec : AsymptoticallySecure (fun n A => guessAdvantage (cpaGame (S n) A)) AdmCPA) :
    AsymptoticallySecure (fun n B => guessAdvantage (bitGame (lrCpaExp (S n) B))) AdmLR := by
  intro B hB
  obtain ⟨p, hp, hadm⟩ := hred B hB
  obtain ⟨N, d, hN⟩ := exists_eval_le_pow (p + 1)
  refine ((hsec _ hadm).mul_of_poly_bound (g := fun n => ((p.eval n + 1 : ℕ) : ℝ)) (d := d)
    ⟨N, fun n hn => ⟨by positivity, by simpa using hN n hn⟩⟩).mono fun n => ?_
  exact (LRCPAAdversary.guessAdvantage_bitGame_lrCpaExp_eq (S n) (hp n) (Nat.le_succ _)).le

-- The instance for adversaries making polynomially many queries.
theorem asymptoticallySecure_lrCpaExp_of_polyQueryCPASecure {M K C R : ℕ → Type*}
    [∀ n, Inhabited (M n)] [∀ n, Nonempty (R n)] (S : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))
    (hsec : PolyQueryCPASecure S fun n => R n × ℕ) :
    AsymptoticallySecure (Adv := fun n => LRCPAAdversary (M n) (C n) (R n))
      (fun n B => guessAdvantage (bitGame (lrCpaExp (S n) B)))
      (PolyQueryBounded fun _ q B => B.QueryBounded q) :=
  asymptoticallySecure_lrCpaExp S _ _
    (fun _ hB => hB.elim fun p hp => ⟨p, hp, p, fun n =>
      LRCPAAdversary.toCPA_queryBounded (hp n) _⟩) hsec

/-- **Multi-challenge left-or-right CPA security from single-challenge security**
(Bellare, Desai, Jokipii and Rogaway, Theorem 4).

1. Let `S` be a private-key encryption scheme (`SymmEncScheme`) whose message type has a default
   element, with keys and ciphertexts in any types, let `Q ≥ 1`, and let `B` be a multi-challenge
   left-or-right CPA adversary (`LRCPAAdversary`), with coins in any type, making at most `Q`
   adaptive queries along every path. In the multi-challenge experiment `lrCpaExp` with a uniform
   bit `b` (`bitGame`), a key is drawn and every query `(m₀, m₁)` of `B` is answered by a fresh
   encryption of `m_b` under that key. The guessing advantage `|Pr[b̂ = b] - 1/2|` of `B` in it is
   at most `Q` times the guessing advantage of the reduction `B.toCPA Q` (`LRCPAAdversary.toCPA`)
   in the CPA indistinguishability experiment `cpaGame`, which has one left-or-right challenge and
   an encryption oracle. The reduction draws an index `i < Q` uniformly, answers the queries of `B`
   before number `i` (counting from `0`) by encryption-oracle queries on their right messages,
   submits query number `i` as its challenge (two default messages if `B` stops before it), and
   answers the later queries by oracle queries on their left messages.
2. Let `S n` be such a scheme for every `n`. Let a class of admissible families of multi-challenge
   adversaries with coins in `R n` and a class of admissible families of CPA adversaries
   (`CPAAdversary`) with coins in `R n × ℕ` be given such that every admissible family `B` of
   multi-challenge adversaries has a polynomial `p` with natural coefficients for which every `B n`
   makes at most `p n` queries along every path and the family of reductions
   `n ↦ (B n).toCPA (p n + 1)` is admissible. If every admissible family of CPA adversaries has
   negligible guessing advantage in `cpaGame` (`AsymptoticallySecure`), then every admissible family
   of multi-challenge adversaries has negligible guessing advantage in the multi-challenge
   experiment.

Both parts measure the two experiments by their guessing advantages. A distinguishing advantage
`|Pr[W₀] - Pr[W₁]|`, for the events `W_b` that the adversary outputs `1` when the bit is `b`, is
twice the guessing advantage (`guessAdvantage_bitGame`); Bellare et al. measure both experiments by
`Pr[W₁] - Pr[W₀]`, and their bound has the same factor `Q`.

Source: M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A concrete security treatment of
symmetric encryption*, FOCS 1997, full version, Definitions 1 and 3 and Theorem 4; D. Boneh and
V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 5.2 (the proof of
Theorem 5.1), Section 5.3 (Attack Game 5.2) and Exercise 5.3. -/
theorem multi_challenge_cpa_of_single_challenge :
    (∀ {M : Type u₁} {K : Type u₂} {C : Type u₃} {R : Type u₄} [Inhabited M]
      (S : SymmEncScheme M K C) (B : LRCPAAdversary M C R) (Q : ℕ) [NeZero Q],
      B.QueryBounded Q →
        guessAdvantage (bitGame (lrCpaExp S B)) ≤ Q * guessAdvantage (cpaGame S (B.toCPA Q))) ∧
    ∀ {M : ℕ → Type u₁} {K : ℕ → Type u₂} {C : ℕ → Type u₃} {R : ℕ → Type u₄}
      [∀ n, Inhabited (M n)] (S : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))
      (AdmLR : ((n : ℕ) → LRCPAAdversary (M n) (C n) (R n)) → Prop)
      (AdmCPA : ((n : ℕ) → CPAAdversary (M n) (C n) (R n × ℕ)) → Prop),
      (∀ B, AdmLR B → ∃ p : Polynomial ℕ, (∀ n, (B n).QueryBounded (p.eval n)) ∧
        AdmCPA fun n => (B n).toCPA (p.eval n + 1)) →
      AsymptoticallySecure (fun n A => guessAdvantage (cpaGame (S n) A)) AdmCPA →
      AsymptoticallySecure (fun n B => guessAdvantage (bitGame (lrCpaExp (S n) B))) AdmLR :=
  ⟨fun S _ _ _ hB => (LRCPAAdversary.guessAdvantage_bitGame_lrCpaExp_eq S hB le_rfl).le,
    fun S AdmLR AdmCPA hred hsec => asymptoticallySecure_lrCpaExp S AdmLR AdmCPA hred hsec⟩

end Cslib.Crypto.Framework
