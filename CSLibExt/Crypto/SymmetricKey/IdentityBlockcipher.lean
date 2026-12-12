/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.KeyRecovery
public import CSLibExt.Crypto.SymmetricKey.PRP
public import Mathlib.Data.FinEnum

/-!
# Key recovery versus PRP security for the identity blockcipher

The identity blockcipher $E_K(x) = x$, with $k$-bit keys and $\ell$-bit blocks, is as secure as
possible against key recovery and not at all a pseudorandom permutation: every key-recovery
adversary outputs the key with probability $2^{-k}$, and one query at $0^\ell$ tells it from a
uniformly random permutation with advantage $1 - 2^{-\ell}$.

## Main results

* `Cslib.Crypto.KeyRecovery.keyRecoverySuccessRate_one_and_prpAdvantage_one`: both values.

## Implementation notes

* Keys and blocks are bit vectors, `BitVec k` and `BitVec ℓ`, and the cipher is the constant
  family `fun _ => 1` of identity permutations. Key recovery is measured by
  `keyRecoverySuccessRate`, for every finite nonempty coin type and with no bound on the queries,
  and distinguishing by `prpAdvantage`, here for a distinguisher without coins (`Unit`).
* Against the identity oracle the adversary's output depends on its coins only, so for each coin
  value exactly one key is recovered. A uniformly random permutation fixes $0^\ell$ with
  probability $2^{-\ell}$, as the permutations sending $0^\ell$ to any given block are equally
  many.

## References

* M. Bellare and P. Rogaway, *Introduction to Modern Cryptography*, May 11, 2005, as posted by
  P. Rogaway: §4.7, Definition 4.12 (p. 73) and Example 4.15 (p. 77).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023,
  as posted by the authors: §4.7.2, Attack Game 4.4 (p. 155) and the remark after it (p. 156).
-/

@[expose] public section

namespace Cslib.Crypto.KeyRecovery

open Finset Cslib.Crypto.Framework Cslib.Crypto.PRP

universe u

-- There are `2 ^ n` bit vectors of length `n`.
private theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

-- The permutations of a finite type that fix a point `a`, counted `|X|` times, are all of them:
-- for each `b`, as many permutations send `a` to `b` as fix `a`.
private theorem card_filter_apply_eq_self_mul {X : Type*} [Fintype X] [DecidableEq X] (a : X) :
    (univ.filter fun π : Equiv.Perm X => π a = a).card * Fintype.card X =
      Fintype.card (Equiv.Perm X) := by
  have hfib : ∀ b, (univ.filter fun π : Equiv.Perm X => π a = b).card =
      (univ.filter fun π : Equiv.Perm X => π a = a).card := by
    intro b
    refine card_bij (fun π _ => Equiv.swap a b * π) ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      rw [Equiv.Perm.mul_apply, hπ, Equiv.swap_apply_right]
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      refine ⟨Equiv.swap a b * σ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum : Fintype.card (Equiv.Perm X) =
      ∑ b : X, (univ.filter fun π : Equiv.Perm X => π a = b).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm X => π a) fun _ _ => mem_univ _
  rw [hsum, sum_congr rfl fun b _ => hfib b, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **Key recovery versus PRP security for the identity blockcipher.** For $k, \ell \in \mathbb{N}$,
let $E : \{0,1\}^k \times \{0,1\}^\ell \to \{0,1\}^\ell$ be the blockcipher with $E_K(x) = x$ for
every $k$-bit key $K$ and every $\ell$-bit input $x$.

1. A key-recovery adversary $B$ draws coins uniformly from a finite nonempty set, independently of
   a uniform key $K$, asks adaptively chosen queries $x$, each answered by $E_K(x)$, and outputs a
   key; its success probability $P_{\mathrm{rec}}(B, E)$ is the probability that it outputs $K$.
   Every key-recovery adversary $B$ against $E$ has $P_{\mathrm{rec}}(B, E) = 2^{-k}$, whatever
   its coins and however many queries it asks.
2. The PRP advantage against $E$ of a distinguisher $A$ with oracle access is
   $\lvert \Pr[A^{E_K} = 1] - \Pr[A^{\pi} = 1] \rvert$, for a uniform key $K$ and a uniformly
   random permutation $\pi$ of $\{0,1\}^\ell$. The distinguisher $A$ that queries its oracle $g$
   once, at the all-zero block $0^\ell$, and returns $1$ exactly when $g(0^\ell) = 0^\ell$ has PRP
   advantage $1 - 2^{-\ell}$ against $E$.

Source: derived here, for Example 4.15 of M. Bellare and P. Rogaway, *Introduction to Modern
Cryptography*, May 11, 2005, as posted by P. Rogaway (the version read): Example 4.15 (p. 77),
with the kr-advantage of Definition 4.12 (p. 73), which is stated there for every adversary,
whatever its running time and number of queries, and with the prp-cpa advantage of the one-query
adversary bounded below by $1 - 2^{-\ell}$, the explanation after it giving the value
$1 - 2^{-\ell}$. Also derived here, for the remark after Attack Game 4.4 in §4.7.2 (p. 156) of
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, as
posted by the authors (the version read), which states in words, with no values, that key
recovery is not possible for the constant block cipher $E(k, x) = x$ while it is easily
distinguished from a random permutation. -/
theorem keyRecoverySuccessRate_one_and_prpAdvantage_one (k ℓ : ℕ) :
    (∀ (R : Type u) [Fintype R] [Nonempty R]
        (B : R → OracleComp (BitVec ℓ) (BitVec ℓ) (BitVec k)),
      keyRecoverySuccessRate B (fun _ => 1) = 1 / 2 ^ k) ∧
    prpAdvantage (fun _ : BitVec k => (1 : Equiv.Perm (BitVec ℓ)))
        (fun _ : Unit => OracleComp.query 0 fun y => OracleComp.done (decide (y = 0))) =
      1 - 1 / 2 ^ ℓ := by
  constructor
  · intro R _ _ B
    set out : R → BitVec k := fun r => OracleComp.run (fun x => x) (B r) with hout
    have hgame : keyRecoveryGame B (fun _ => (1 : Equiv.Perm (BitVec ℓ))) =
        (Cslib.Probability.PMF.uniformOfFintype (BitVec k × R)).map
          fun p => decide (out p.2 = p.1) := by
      unfold keyRecoveryGame
      rw [← Cslib.Probability.PMF.uniformOfFintype_prod (BitVec k) R, PMF.map_bind]
      congr 1
      funext k'
      rw [PMF.map_comp]
      congr 1
      funext r
      exact decide_eq_decide.mpr Iff.rfl
    unfold keyRecoverySuccessRate
    rw [hgame, winProb_map_uniform]
    have hcount : (univ.filter fun p : BitVec k × R => decide (out p.2 = p.1) = true).card =
        Fintype.card R := by
      let e : R ↪ BitVec k × R := ⟨fun r => (out r, r), fun a b hab => congrArg Prod.snd hab⟩
      have h : (univ.filter fun p : BitVec k × R => decide (out p.2 = p.1) = true) =
          univ.map e := by
        ext p
        simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_map]
        constructor
        · intro hp
          exact ⟨p.2, Prod.ext hp rfl⟩
        · rintro ⟨r, rfl⟩
          rfl
      rw [h, card_map, card_univ]
    rw [hcount, Fintype.card_prod, card_bitVec]
    have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    push_cast
    field_simp
  · have hreal : winProb (prpReal (fun _ : BitVec k => (1 : Equiv.Perm (BitVec ℓ)))
        (fun _ : Unit => OracleComp.query 0 fun y => OracleComp.done (decide (y = 0)))) = 1 := by
      unfold prpReal
      rw [winProb_map_uniform]
      have h : (univ.filter fun ω : BitVec k × Unit =>
          OracleComp.run ⇑(1 : Equiv.Perm (BitVec ℓ))
            (OracleComp.query (0 : BitVec ℓ) fun y => OracleComp.done (decide (y = 0))) =
              true) = univ := by
        ext ω
        simp [OracleComp.run]
      rw [h, card_univ]
      have hpos : (0 : ℝ) < Fintype.card (BitVec k × Unit) := by exact_mod_cast Fintype.card_pos
      field_simp
    have hrand : winProb (prpRand
        (fun _ : Unit => OracleComp.query (0 : BitVec ℓ) fun y =>
          OracleComp.done (decide (y = 0)))) = 1 / 2 ^ ℓ := by
      unfold prpRand
      rw [winProb_map_uniform]
      have h : (univ.filter fun ω : Equiv.Perm (BitVec ℓ) × Unit =>
          OracleComp.run ⇑ω.1
            (OracleComp.query (0 : BitVec ℓ) fun y => OracleComp.done (decide (y = 0))) =
              true) = (univ.filter fun π : Equiv.Perm (BitVec ℓ) => π 0 = 0) ×ˢ univ := by
        ext ⟨π, u⟩
        cases u
        simp [OracleComp.run]
      have hc := card_filter_apply_eq_self_mul (0 : BitVec ℓ)
      rw [card_bitVec] at hc
      rw [h, card_product, card_univ, Fintype.card_unit, mul_one, Fintype.card_prod,
        Fintype.card_unit, mul_one, ← hc]
      have hpos : (0 : ℝ) < ((univ.filter fun π : Equiv.Perm (BitVec ℓ) => π 0 = 0).card : ℝ) := by
        have : 0 < Fintype.card (Equiv.Perm (BitVec ℓ)) := Fintype.card_pos
        rw [← hc] at this
        exact_mod_cast pos_of_mul_pos_left this (Nat.zero_le _)
      push_cast
      field_simp
    unfold prpAdvantage advantage
    rw [hreal, hrand]
    have h2 : (1 : ℝ) / 2 ^ ℓ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (by linarith)]

end Cslib.Crypto.KeyRecovery
