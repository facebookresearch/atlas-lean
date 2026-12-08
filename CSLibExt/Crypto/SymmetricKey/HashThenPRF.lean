/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Presampling
public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import CSLibExt.Crypto.Hash.ComputationalUniversalHashing
public import CSLibExt.Crypto.SymmetricKey.PRF

/-!
# PRF(UHF) composition

Hashing a long message with a universal hash function and applying a pseudorandom function to the
digest gives a pseudorandom function on long messages (Boneh and Shoup, Section 7.3). This file
proves the concrete bounds of Boneh and Shoup's Theorem 7.7 for the composition
`F'((k₁, k₂), m) = F(k₂, H(k₁, m))` (`HashThenPRF.prfUhf`, their equation (7.18)), with the PRF
experiment of `Cslib.Crypto.PRF` and the collision experiments of `Cslib.Crypto.UniversalHashing`.

* `HashThenPRF.prfReduction H D` is the PRF adversary `B_F` of the proof: it samples the hash key
  itself and answers each query `m` of the distinguisher `D` by querying its own oracle at
  `H(k₁, m)`. It makes as many queries as `D` (`HashThenPRF.isQueryBounded_prfReduction`), and in
  the real world it runs the PRF experiment for `F'` exactly (`HashThenPRF.prfReal_prfUhf`).
* `HashThenPRF.collisionFinder Q D` is the `Q`-query UHF adversary `B'_H`: it runs `D` against a
  random function sampled lazily from a tape of `Q` uniform answers, without any hash key, and
  outputs the list of `D`'s queries (`HashThenPRF.length_collisionFinder_le`).
* `HashThenPRF.prfAdvantage_prfUhf_le_batch` is the bound (7.20): the PRF advantage of a
  distinguisher making at most `Q` queries against `F'` is at most the PRF advantage of `B_F`
  against `F` plus the probability that `B'_H` wins the batch collision experiment (Attack
  Game 7.2).
* `UniversalHashing.winProb_batchCollisionGame_le` is Lemma 7.1, inequality (7.2): a list
  adversary with at most `Q` entries wins the batch collision experiment with probability at most
  `Q² / 2` times the probability that `UniversalHashing.pairOfBatch`, which outputs the entries at
  two uniformly chosen positions, wins the pair collision experiment (Attack Game 7.1).
* `HashThenPRF.prfAdvantage_prfUhf_le` is the bound (7.19), for `Q ≥ 1`.
* `BoundedUniversalHashing.IsBoundedUniversal.winProb_pairCollisionGame_le`: against an
  `ε`-bounded universal hash function (Definition 7.2, in the form (7.1)), every pair adversary
  wins with probability at most `ε`, so (7.19) applies to statistical universal hash functions.

The bounds are concrete inequalities for fixed finite types. The asymptotic conclusion of
Theorem 7.7, that `F'` is a secure PRF, is not derived here.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Definition 7.2, equation (7.1), Attack Games 7.1 and 7.2, Lemma 7.1, equation (7.18) and
  Theorem 7.7.
-/

@[expose] public section

namespace Cslib.Crypto.UniversalHashing

open Cslib.Crypto.Framework

/-- **The pair adversary of Lemma 7.1** (Boneh and Shoup, proof of Lemma 7.1). Let `A` be a list
adversary with coins in `R`, let `Q` be a natural number and let `m₀` be a message. The pair
adversary has coins `(r, i, j) ∈ R × Fin Q × Fin Q`: it runs `A` on `r` and outputs the entries
at positions `i` and `j` of the list `A r`, with `m₀` in place of a position past its end. -/
def pairOfBatch {M R : Type*} (Q : ℕ) (m₀ : M) (A : R → List M) (ω : R × Fin Q × Fin Q) :
    M × M :=
  ((A ω.1).getD (ω.2.1 : ℕ) m₀, (A ω.1).getD (ω.2.2 : ℕ) m₀)

/-- **Single pairs bound multi-query collisions** (Boneh and Shoup, Lemma 7.1, inequality (7.2)).
Let `H` be a keyed hash function with a finite nonempty key type, `valid` a validity predicate on
messages, `Q ≥ 1` a natural number, `m₀` a message and `A` a list adversary with finite nonempty
coins whose lists have at most `Q` entries. Then the probability that `A` wins the batch collision
experiment for `H` is at most `Q² / 2` times the probability that the pair adversary
`pairOfBatch Q m₀ A` wins the pair collision experiment for `H`. -/
theorem winProb_batchCollisionGame_le {K M Y R : Type*} [Fintype K] [Nonempty K] [Fintype R]
    [Nonempty R] (H : K → M → Y) (valid : M → Prop) (Q : ℕ) [NeZero Q] (m₀ : M)
    (A : R → List M) (hA : ∀ r, (A r).length ≤ Q) :
    winProb (batchCollisionGame H valid A) ≤
      (Q : ℝ) ^ 2 / 2 * winProb (pairCollisionGame H valid (pairOfBatch Q m₀ A)) := by
  classical
  rw [winProb_batchCollisionGame, winProb_pairCollisionGame]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hKne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hK
  have hRne : (Fintype.card R : ℝ) ≠ 0 := ne_of_gt hR
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQ
  have hcount : 2 * (Finset.univ.filter fun kr : K × R => ∃ x ∈ A kr.2, ∃ y ∈ A kr.2,
      x ≠ y ∧ valid x ∧ valid y ∧ H kr.1 x = H kr.1 y).card
      ≤ (Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card := by
    rw [Finset.card_filter, Finset.card_filter]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro r _
    by_cases hbr : ∃ x ∈ A r, ∃ y ∈ A r,
      x ≠ y ∧ valid x ∧ valid y ∧ H k x = H k y
    · rw [ite_eq_left hbr]
      have hfib : (∑ i : Fin Q, ∑ j : Fin Q,
          (if (pairOfBatch Q m₀ A (r, (i, j))).1 ≠ (pairOfBatch Q m₀ A (r, (i, j))).2 ∧
          valid (pairOfBatch Q m₀ A (r, (i, j))).1 ∧
          valid (pairOfBatch Q m₀ A (r, (i, j))).2 ∧
          H k (pairOfBatch Q m₀ A (r, (i, j))).1 = H k (pairOfBatch Q m₀ A (r, (i, j))).2
          then 1 else 0))
          = (Finset.univ.filter fun ij : Fin Q × Fin Q =>
            (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ≠
              (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
            valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ∧
            valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
            H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 =
              H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [hfib]
      obtain ⟨x, hxm, y, hym, hne, hvx, hvy, hcol⟩ := hbr
      obtain ⟨a, ha⟩ := List.get_of_mem hxm
      obtain ⟨b, hb⟩ := List.get_of_mem hym
      have hia : (A r).getD a.val m₀ = x := by
        rw [List.getD_eq_getElem _ _ a.isLt, ← List.get_eq_getElem, ha]
      have hib : (A r).getD b.val m₀ = y := by
        rw [List.getD_eq_getElem _ _ b.isLt, ← List.get_eq_getElem, hb]
      set ia : Fin Q := ⟨a.val, lt_of_lt_of_le a.isLt (hA r)⟩ with hia_def
      set ib : Fin Q := ⟨b.val, lt_of_lt_of_le b.isLt (hA r)⟩ with hib_def
      have hia' : (A r).getD ia.val m₀ = x := hia
      have hib' : (A r).getD ib.val m₀ = y := hib
      have habv : a.val = b.val → False := by
        intro habv
        apply hne
        rw [← hia, ← hib, habv]
      have hab : ia ≠ ib := by
        intro hcon
        have hval : ia.val = ib.val := congrArg Fin.val hcon
        have habv' : a.val = b.val := hval
        exact habv habv'
      have hmem1 : (ia, ib) ∈ Finset.univ.filter fun ij : Fin Q × Fin Q =>
          (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ≠
            (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
          valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ∧
          valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
          H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 =
            H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have e1 : (pairOfBatch Q m₀ A (r, (ia, ib))).1 = x := hia'
        have e2 : (pairOfBatch Q m₀ A (r, (ia, ib))).2 = y := hib'
        rw [e1, e2]
        exact ⟨hne, hvx, hvy, hcol⟩
      have hmem2 : (ib, ia) ∈ Finset.univ.filter fun ij : Fin Q × Fin Q =>
          (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ≠
            (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
          valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ∧
          valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
          H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 =
            H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have e1 : (pairOfBatch Q m₀ A (r, (ib, ia))).1 = y := hib'
        have e2 : (pairOfBatch Q m₀ A (r, (ib, ia))).2 = x := hia'
        rw [e1, e2]
        exact ⟨Ne.symm hne, hvy, hvx, hcol.symm⟩
      have hnin : (ia, ib) ∉ ({(ib, ia)} : Finset (Fin Q × Fin Q)) := by
        simp only [Finset.mem_singleton]
        exact fun h => hab (Prod.ext_iff.mp h).1
      have hcard2 : ({(ia, ib), (ib, ia)} : Finset (Fin Q × Fin Q)).card = 2 := by
        rw [Finset.card_insert_of_notMem hnin, Finset.card_singleton]
      calc (2 : ℕ) * 1 = ({(ia, ib), (ib, ia)} : Finset (Fin Q × Fin Q)).card := by
            rw [hcard2]
        _ ≤ (Finset.univ.filter fun ij : Fin Q × Fin Q =>
            (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ≠
              (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
            valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 ∧
            valid (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2 ∧
            H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).1 =
              H k (pairOfBatch Q m₀ A (r, (ij.1, ij.2))).2).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact hmem1
          · exact hmem2
    · rw [ite_eq_right hbr, mul_zero]
      exact Nat.zero_le _
  have hmain : (2 : ℝ) * (Finset.univ.filter fun kr : K × R => ∃ x ∈ A kr.2, ∃ y ∈ A kr.2,
      x ≠ y ∧ valid x ∧ valid y ∧ H kr.1 x = H kr.1 y).card
      ≤ (Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card := by
    exact_mod_cast hcount
  have hfactor : (Q : ℝ) ^ 2 / 2 * ((Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card /
        ((Fintype.card K : ℝ) * ((Fintype.card R : ℝ) * ((Q : ℝ) * (Q : ℝ)))))
      = (Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card /
        (2 * ((Fintype.card K : ℝ) * (Fintype.card R : ℝ))) := by
    field_simp
  rw [hfactor, div_le_iff₀
    (mul_pos hK hR : (0 : ℝ) < (Fintype.card K : ℝ) * (Fintype.card R : ℝ))]
  have hfactor2 : (Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card /
        (2 * ((Fintype.card K : ℝ) * (Fintype.card R : ℝ))) *
        ((Fintype.card K : ℝ) * (Fintype.card R : ℝ))
      = (Finset.univ.filter fun kr : K × (R × Fin Q × Fin Q) =>
        (pairOfBatch Q m₀ A kr.2).1 ≠ (pairOfBatch Q m₀ A kr.2).2 ∧
        valid (pairOfBatch Q m₀ A kr.2).1 ∧ valid (pairOfBatch Q m₀ A kr.2).2 ∧
        H kr.1 (pairOfBatch Q m₀ A kr.2).1 =
          H kr.1 (pairOfBatch Q m₀ A kr.2).2).card / 2 := by
    field_simp
  rw [hfactor2]
  linarith

end Cslib.Crypto.UniversalHashing

namespace Cslib.Crypto.BoundedUniversalHashing.IsBoundedUniversal

open Cslib.Crypto.Framework Cslib.Crypto.UniversalHashing

/-- **A statistical universal hash function resists every pair adversary** (Boneh and Shoup,
Definition 7.2, in the form (7.1)). If `H` is `ε`-bounded universal, then for every validity
predicate and every pair adversary with finite nonempty coins, the probability of winning the pair
collision experiment for `H` is at most `ε`. -/
theorem winProb_pairCollisionGame_le {K M Y R : Type*} [Fintype K] [Nonempty K] [Fintype R]
    [Nonempty R] {H : K → M → Y} {ε : ℝ} (h : IsBoundedUniversal H ε) (valid : M → Prop)
    (A : R → M × M) : winProb (pairCollisionGame H valid A) ≤ ε := by
  classical
  obtain ⟨-, hε, hbound⟩ := h
  rw [winProb_pairCollisionGame, Fintype.card_prod, Nat.cast_mul]
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) * Fintype.card R)]
  have hper : ∀ r : R, ((Finset.univ.filter fun k : K => (A r).1 ≠ (A r).2 ∧
      valid (A r).1 ∧ valid (A r).2 ∧ H k (A r).1 = H k (A r).2).card : ℝ)
      ≤ ε * Fintype.card K := by
    intro r
    by_cases hne : (A r).1 ≠ (A r).2 ∧ valid (A r).1 ∧ valid (A r).2
    · have hfil : Finset.univ.filter (fun k : K => (A r).1 ≠ (A r).2 ∧ valid (A r).1 ∧
          valid (A r).2 ∧ H k (A r).1 = H k (A r).2)
          = Finset.univ.filter (fun k : K => H k (A r).1 = H k (A r).2) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2.2.2, fun h => ⟨hne.1, hne.2.1, hne.2.2, h⟩⟩
      rw [hfil]
      have hb := hbound (A r).1 (A r).2 hne.1
      simp only [Cslib.Crypto.BoundedUniversalHashing.collisionProbability] at hb
      rw [div_le_iff₀ hK] at hb
      exact hb
    · have hempty : Finset.univ.filter (fun k : K => (A r).1 ≠ (A r).2 ∧ valid (A r).1 ∧
          valid (A r).2 ∧ H k (A r).1 = H k (A r).2) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        exact iff_false_intro fun h => hne ⟨h.1, h.2.1, h.2.2.1⟩
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  have hdecomp : (Finset.univ.filter fun kr : K × R => (A kr.2).1 ≠ (A kr.2).2 ∧
      valid (A kr.2).1 ∧ valid (A kr.2).2 ∧ H kr.1 (A kr.2).1 = H kr.1 (A kr.2).2).card
      = ∑ r : R, (Finset.univ.filter fun k : K => (A r).1 ≠ (A r).2 ∧ valid (A r).1 ∧
        valid (A r).2 ∧ H k (A r).1 = H k (A r).2).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_filter]
  rw [hdecomp, Nat.cast_sum]
  have hsum : (∑ r : R, ((Finset.univ.filter fun k : K => (A r).1 ≠ (A r).2 ∧
      valid (A r).1 ∧ valid (A r).2 ∧ H k (A r).1 = H k (A r).2).card : ℝ))
      ≤ ∑ r : R, ε * (Fintype.card K : ℝ) := Finset.sum_le_sum fun r _ => hper r
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : (Fintype.card R : ℝ) * (ε * Fintype.card K)
      = ε * ((Fintype.card K : ℝ) * Fintype.card R) := by ring
  rw [heq] at hsum
  exact hsum

end Cslib.Crypto.BoundedUniversalHashing.IsBoundedUniversal

namespace Cslib.Crypto.HashThenPRF

open Cslib.Crypto.Framework Cslib.Crypto.UniversalHashing
open Cslib.Crypto.PRF (prfAdvantage prfReal)

/-- **PRF(UHF) composition** (Boneh and Shoup, equation (7.18)). For a keyed hash function
`H : K_H → M → X` and a keyed function `F : K_F → X → T`, the composition has keys
`(k₁, k₂) ∈ K_H × K_F` and maps a message `m` to `F(k₂, H(k₁, m))`. -/
def prfUhf {KH KF M X T : Type*} (H : KH → M → X) (F : KF → X → T) (k : KH × KF) (m : M) : T :=
  F k.2 (H k.1 m)

/-- **The PRF adversary of Theorem 7.7** (Boneh and Shoup, `B_F` in the proof of Theorem 7.7).
From a distinguisher `D` for keyed functions on `M`, with coins in `S`, it has coins
`(k₁, s) ∈ K_H × S`: it runs `D` on `s`, replaces each query `m` by the query `H(k₁, m)` to its
own oracle and hands the answer to `D` unchanged (`OracleComp.reindex`). -/
def prfReduction {KH M X T S : Type*} (H : KH → M → X) (D : S → OracleComp M T Bool)
    (ω : KH × S) : OracleComp X T Bool :=
  OracleComp.reindex (H ω.1) (fun _ t => t) (D ω.2)

/-- **The PRF adversary makes as many queries as the distinguisher.** If `D` makes at most `Q`
queries along every path for every choice of its coins, then so does `prfReduction H D` for every
choice of its coins. -/
theorem isQueryBounded_prfReduction {KH M X T S : Type*} (H : KH → M → X)
    (D : S → OracleComp M T Bool) {Q : ℕ} (hD : ∀ s, FreeM.IsQueryBounded Q (D s))
    (ω : KH × S) : FreeM.IsQueryBounded Q (prfReduction H D ω) := by
  rw [prfReduction]
  exact OracleComp.isQueryBounded_reindex _ _ (hD ω.2)

/-- **The PRF adversary in the real world** (Boneh and Shoup, Game 0 in the proof of
Theorem 7.7). For finite nonempty key and coin types, the real world of the PRF experiment for the
composition `prfUhf H F` with distinguisher `D` is the real world of the PRF experiment for `F`
with the PRF adversary `prfReduction H D`. -/
theorem prfReal_prfUhf {KH KF M X T S : Type*} [Fintype KH] [Nonempty KH] [Fintype KF]
    [Nonempty KF] [Fintype S] [Nonempty S] (H : KH → M → X) (F : KF → X → T)
    (D : S → OracleComp M T Bool) : prfReal (prfUhf H F) D = prfReal F (prfReduction H D) := by
  unfold prfReal prfReduction prfUhf
  simp only [OracleComp.run_reindex]
  let e : (KH × KF) × S ≃ KF × (KH × S) :=
    { toFun := fun ω => (ω.1.2, (ω.1.1, ω.2))
      invFun := fun ω => ((ω.2.1, ω.1), ω.2.2)
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, _, _⟩; rfl }
  have hfun : (fun ω : (KH × KF) × S => (D ω.2).run fun m => F ω.1.2 (H ω.1.1 m)) =
      (fun ω : KF × (KH × S) => (D ω.2.2).run fun m => F ω.1 (H ω.2.1 m)) ∘ e := rfl
  rw [hfun, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e]

/-- **The queries of an oracle algorithm, as its output.** For a list `pre` and an adaptive oracle
algorithm `c`, `queryLog pre c` asks the queries of `c`, hands the answers to `c`, and outputs
`pre` followed by the list of the queries in order (`run_queryLog`). -/
def queryLog {X Y α : Type*} (pre : List X) : OracleComp X Y α → OracleComp X Y (List X)
  | .pure _ => .pure pre
  | .liftBind x k => .liftBind x fun y => queryLog (pre ++ [x]) (k y)

/-- **Running the query log.** Against a deterministic oracle `O`, `queryLog pre c` outputs `pre`
followed by the list of the queries that `c` asks against `O`. -/
theorem run_queryLog {X Y α : Type*} (O : X → Y) (pre : List X) (c : OracleComp X Y α) :
    (queryLog pre c).run O = pre ++ c.queries O := by
  induction c generalizing pre with
  | pure a => simp only [queryLog, OracleComp.run, OracleComp.queries, List.append_nil]
  | liftBind x k ih =>
    simp only [queryLog, OracleComp.run, OracleComp.queries, ih, List.append_assoc,
      List.cons_append, List.nil_append]

/-- **The multi-query UHF adversary of Theorem 7.7** (Boneh and Shoup, `B'_H` in the proof of
Theorem 7.7). From a distinguisher `D` with coins in `S` and a number `Q`, it has coins
`(t, s) ∈ (Fin Q → T) × S`: it runs `D` on `s` against a random function sampled lazily from the
tape `t`, which answers a repeated query as before and a new query asked as the `n`-th query with
`t n` (`OracleComp.runLazy`), and outputs the list of `D`'s queries, or the empty list if the tape
runs out. It never uses a hash key. -/
def collisionFinder {M T S : Type*} [DecidableEq M] (Q : ℕ) (D : S → OracleComp M T Bool)
    (ω : (Fin Q → T) × S) : List M :=
  OracleComp.runLazy ω.1 [] 0 LazySampling.Table.empty (queryLog [] (D ω.2))

private theorem length_runLazy_queryLog_le {M T : Type*} [DecidableEq M] (Q : ℕ)
    (t : Fin Q → T) : ∀ (q : ℕ) (c : OracleComp M T Bool),
    FreeM.IsQueryBounded q c → ∀ (pre : List M) (n : ℕ) (tab : LazySampling.Table M T),
      pre.length + q ≤ Q → pre.length ≤ n →
      (OracleComp.runLazy t [] n tab (queryLog pre c)).length ≤ Q
  | _, .pure _, _, pre, _, _, hQ, _ => by
    show pre.length ≤ Q
    omega
  | 0, .liftBind _ _, hc, _, _, _, _, _ => hc.elim
  | q' + 1, .liftBind x k, hc, pre, n, tab, hQ, hn => by
    have hqx : queryLog pre (.liftBind x k : OracleComp M T Bool) =
        (.liftBind x fun y => queryLog (pre ++ [x]) (k y)) := rfl
    rw [hqx]
    cases hp : tab x with
    | some a =>
      rw [OracleComp.runLazy_liftBind_of_some t [] n _ hp]
      exact length_runLazy_queryLog_le Q t q' (k a) (hc a) (pre ++ [x]) (n + 1) tab
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    | none =>
      by_cases hnQ : n < Q
      · rw [OracleComp.runLazy_liftBind_of_none t [] hnQ _ hp]
        exact length_runLazy_queryLog_le Q t q' (k (t ⟨n, hnQ⟩)) (hc (t ⟨n, hnQ⟩))
          (pre ++ [x]) (n + 1) _
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      · have hrw : OracleComp.runLazy t [] n tab
            (.liftBind x fun y => queryLog (pre ++ [x]) (k y)) = [] := by
          simp only [OracleComp.runLazy, hp, hnQ, dite_false]
        rw [hrw]
        exact Nat.zero_le Q

/-- **The collision finder is a `Q`-query UHF adversary** (Boneh and Shoup, Theorem 7.7). If `D`
makes at most `Q` queries along every path for every choice of its coins, then every list that
`collisionFinder Q D` outputs has at most `Q` entries. -/
theorem length_collisionFinder_le {M T S : Type*} [DecidableEq M] (Q : ℕ)
    (D : S → OracleComp M T Bool) (hD : ∀ s, FreeM.IsQueryBounded Q (D s))
    (ω : (Fin Q → T) × S) : (collisionFinder Q D ω).length ≤ Q := by
  rw [collisionFinder]
  exact length_runLazy_queryLog_le Q ω.1 Q (D ω.2) (hD ω.2) [] 0 _ (by simp) (by simp)

private theorem prfRand_eq_map_runLazy {X T S : Type*} [Fintype X] [DecidableEq X]
    [Fintype T] [Nonempty T] [Fintype S] [Nonempty S] {Q : ℕ}
    (D : S → OracleComp X T Bool) (hD : ∀ s, FreeM.IsQueryBounded Q (D s)) :
    Cslib.Crypto.PRF.prfRand D =
      (Cslib.Probability.PMF.uniformOfFintype ((Fin Q → T) × S)).map
        fun ω => OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty (D ω.2) := by
  unfold Cslib.Crypto.PRF.prfRand
  have hswap : (fun ω : (X → T) × S => (D ω.2).run ω.1)
      = (fun ω : S × (X → T) => (D ω.1).run ω.2) ∘ Equiv.prodComm (X → T) S := rfl
  rw [hswap, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.prodComm (X → T) S),
    uniformOfFintype_map_prod]
  have hswap2 : (fun ω : (Fin Q → T) × S =>
        OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty (D ω.2))
      = (fun ω : S × (Fin Q → T) =>
        OracleComp.runLazy ω.2 false 0 LazySampling.Table.empty (D ω.1)) ∘
        Equiv.prodComm (Fin Q → T) S := rfl
  rw [hswap2, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.prodComm (Fin Q → T) S),
    uniformOfFintype_map_prod]
  have hper : ∀ s : S, (Cslib.Probability.PMF.uniformOfFintype (X → T)).map
        (fun f => (D s).run f) = (Cslib.Probability.PMF.uniformOfFintype (Fin Q → T)).map
        fun t => OracleComp.runLazy t false 0 LazySampling.Table.empty (D s) :=
    fun s => (OracleComp.map_runLazy_empty false (hD s)).symm
  simp only [hper]

private theorem exists_append_runLazy_queryLog {M T : Type*} [DecidableEq M] {Q : ℕ}
    (t : Fin Q → T) : ∀ (q : ℕ) (c : OracleComp M T Bool),
    FreeM.IsQueryBounded q c → ∀ (pre : List M) (n : ℕ) (tab : LazySampling.Table M T),
      n + q ≤ Q →
      ∃ suf, OracleComp.runLazy t [] n tab (queryLog pre c) = pre ++ suf
  | _, .pure _, _, pre, _, _, _ => ⟨[], by
    simp only [queryLog, OracleComp.runLazy, List.append_nil]⟩
  | 0, .liftBind _ _, hc, _, _, _, _ => hc.elim
  | q' + 1, .liftBind x k, hc, pre, n, tab, hnq => by
    have hnQ : n < Q := by omega
    have hqx : queryLog pre (.liftBind x k : OracleComp M T Bool) =
        (.liftBind x fun y => queryLog (pre ++ [x]) (k y)) := rfl
    rw [hqx]
    cases hp : tab x with
    | some a =>
      rw [OracleComp.runLazy_liftBind_of_some t [] n _ hp]
      obtain ⟨suf, hsuf⟩ := exists_append_runLazy_queryLog t q' (k a) (hc a) (pre ++ [x])
        (n + 1) tab (by omega)
      exact ⟨[x] ++ suf, by rw [hsuf, List.append_assoc]⟩
    | none =>
      rw [OracleComp.runLazy_liftBind_of_none t [] hnQ _ hp]
      obtain ⟨suf, hsuf⟩ := exists_append_runLazy_queryLog t q' (k (t ⟨n, hnQ⟩))
        (hc (t ⟨n, hnQ⟩)) (pre ++ [x]) (n + 1) _ (by omega)
      exact ⟨[x] ++ suf, by rw [hsuf, List.append_assoc]⟩

private theorem runLazy_reindex_eq_of_noCollision {KH M X T : Type*} [DecidableEq M]
    [DecidableEq X] (H : KH → M → X) (k1 : KH) {Q : ℕ} (t : Fin Q → T) :
    ∀ (q : ℕ) (c : OracleComp M T Bool) (d : Bool),
    FreeM.IsQueryBounded q c → ∀ (pre : List M) (n : ℕ) (tabM : LazySampling.Table M T)
      (tabX : LazySampling.Table X T),
      n + q ≤ Q →
      (∀ m, tabM m ≠ none → tabX (H k1 m) = tabM m) →
      (∀ x a, tabX x = some a → ∃ m', tabM m' = some a ∧ H k1 m' = x) →
      (∀ m, tabM m ≠ none → m ∈ pre) →
      (¬ ∃ x ∈ OracleComp.runLazy t [] n tabM (queryLog pre c),
        ∃ y ∈ OracleComp.runLazy t [] n tabM (queryLog pre c),
        x ≠ y ∧ H k1 x = H k1 y) →
      OracleComp.runLazy t d n tabX (OracleComp.reindex (H k1) (fun _ z => z) c) =
        OracleComp.runLazy t d n tabM c
  | _, .pure _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [OracleComp.reindex, OracleComp.runLazy]
  | 0, .liftBind _ _, _, hc, _, _, _, _, _, _, _, _, _ => hc.elim
  | q' + 1, .liftBind x k, d, hc, pre, n, tabM, tabX, hnq, hcorr, himg, hsub, hnc => by
    have hnQ : n < Q := by omega
    have hqx : queryLog pre (.liftBind x k : OracleComp M T Bool) =
        (.liftBind x fun y => queryLog (pre ++ [x]) (k y)) := rfl
    have hrx : OracleComp.reindex (H k1) (fun _ z => z)
          (.liftBind x k : OracleComp M T Bool) =
        (.liftBind (H k1 x) fun z =>
          OracleComp.reindex (H k1) (fun _ z => z) (k z)) := rfl
    rw [hrx]
    cases htm : tabM x with
    | some a =>
      have htx : tabX (H k1 x) = some a := by
        rw [hcorr x (by simp [htm]), htm]
      rw [OracleComp.runLazy_liftBind_of_some t d n _ htx,
        OracleComp.runLazy_liftBind_of_some t d n _ htm]
      have hsub' : ∀ m, tabM m ≠ none → m ∈ pre ++ [x] := by
        intro m hm
        simp only [List.mem_append]
        exact Or.inl (hsub m hm)
      refine runLazy_reindex_eq_of_noCollision H k1 t q' (k a) d (hc a) (pre ++ [x])
        (n + 1) tabM tabX (by omega) hcorr himg hsub' ?_
      rw [hqx, OracleComp.runLazy_liftBind_of_some t [] n _ htm] at hnc
      exact hnc
    | none =>
      rw [hqx, OracleComp.runLazy_liftBind_of_none t [] hnQ _ htm] at hnc
      have hncIH := hnc
      obtain ⟨suf, hsuf⟩ := exists_append_runLazy_queryLog t q' (k (t ⟨n, hnQ⟩))
        (hc (t ⟨n, hnQ⟩)) (pre ++ [x]) (n + 1) _ (by omega)
      rw [hsuf] at hnc
      have hxR : x ∈ (pre ++ [x]) ++ suf := by simp
      have hpreR : ∀ m₀, m₀ ∈ pre → m₀ ∈ (pre ++ [x]) ++ suf := by
        intro m₀ hm₀
        simp only [List.mem_append]
        exact Or.inl (Or.inl hm₀)
      have htx : tabX (H k1 x) = none := by
        cases h : tabX (H k1 x) with
        | some a =>
          exfalso
          obtain ⟨m', hm', hH⟩ := himg _ _ h
          have hne' : m' ≠ x := by
            intro heq
            subst heq
            rw [htm] at hm'
            cases hm'
          apply hnc
          exact ⟨m', hpreR m' (hsub m' (by simp [hm'])), x, hxR, hne', hH⟩
        | none => rfl
      rw [OracleComp.runLazy_liftBind_of_none t d hnQ _ htx,
        OracleComp.runLazy_liftBind_of_none t d hnQ _ htm]
      refine runLazy_reindex_eq_of_noCollision H k1 t q' (k (t ⟨n, hnQ⟩)) d
        (hc (t ⟨n, hnQ⟩)) (pre ++ [x]) (n + 1) _ _ (by omega) ?_ ?_ ?_ hncIH
      · intro m₀ hm₀
        by_cases heq : m₀ = x
        · subst heq
          simp only [Function.update_self]
        · rw [Function.update_of_ne heq]
          by_cases hH' : H k1 m₀ = H k1 x
          · exfalso
            rw [Function.update_of_ne heq] at hm₀
            apply hnc
            exact ⟨m₀, hpreR m₀ (hsub m₀ hm₀), x, hxR, heq, hH'⟩
          · rw [Function.update_of_ne hH']
            rw [Function.update_of_ne heq] at hm₀
            exact hcorr m₀ hm₀
      · intro x₀ a₀ hx₀
        by_cases heq : x₀ = H k1 x
        · subst heq
          rw [Function.update_self] at hx₀
          cases hx₀
          exact ⟨x, by simp only [Function.update_self], rfl⟩
        · rw [Function.update_of_ne heq] at hx₀
          obtain ⟨m', hm', hH⟩ := himg _ _ hx₀
          refine ⟨m', ?_, hH⟩
          by_cases heq' : m' = x
          · subst heq'
            exact (heq hH.symm).elim
          · rw [Function.update_of_ne heq']
            exact hm'
      · intro m₀ hm₀
        by_cases heq : m₀ = x
        · subst heq
          simp only [List.mem_append, List.mem_singleton]
          exact Or.inr trivial
        · rw [Function.update_of_ne heq] at hm₀
          simp only [List.mem_append]
          exact Or.inl (hsub m₀ hm₀)

/-- **PRF(UHF) composition, multi-query form** (Boneh and Shoup, Theorem 7.7, inequality (7.20)).
Let `H : K_H → M → X` be a keyed hash function and `F : K_F → X → T` a keyed function, on finite
types with `K_H`, `K_F` and `T` nonempty, and let `D` be a distinguisher with finite nonempty coins
that makes at most `Q` queries along every path. Then the PRF advantage of `D` against the
composition `prfUhf H F` is at most the PRF advantage of `prfReduction H D` against `F` plus the
probability that `collisionFinder Q D` wins the batch collision experiment for `H`. -/
theorem prfAdvantage_prfUhf_le_batch {KH KF M X T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype KF] [Nonempty KF] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype T] [Nonempty T] [Fintype S] [Nonempty S] (H : KH → M → X) (F : KF → X → T)
    (Q : ℕ) (D : S → OracleComp M T Bool) (hD : ∀ s, FreeM.IsQueryBounded Q (D s)) :
    prfAdvantage (prfUhf H F) D ≤
      prfAdvantage F (prfReduction H D) +
        winProb (batchCollisionGame H (fun _ => True) (collisionFinder Q D)) := by
  classical
  have hadv : prfAdvantage (prfUhf H F) D =
      advantage (prfReal F (prfReduction H D)) (Cslib.Crypto.PRF.prfRand D) := by
    unfold prfAdvantage advantage winProb
    rw [prfReal_prfUhf]
  rw [hadv]
  have htri := advantage_triangle (prfReal F (prfReduction H D))
    (Cslib.Crypto.PRF.prfRand (prfReduction H D)) (Cslib.Crypto.PRF.prfRand D)
  have hBF : advantage (prfReal F (prfReduction H D))
      (Cslib.Crypto.PRF.prfRand (prfReduction H D)) =
      prfAdvantage F (prfReduction H D) := rfl
  rw [hBF] at htri
  have hG1 : Cslib.Crypto.PRF.prfRand (prfReduction H D) =
      (Cslib.Probability.PMF.uniformOfFintype ((Fin Q → T) × (KH × S))).map
        fun ω => OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty
          (prfReduction H D ω.2) :=
    prfRand_eq_map_runLazy (prfReduction H D)
      (fun ω => isQueryBounded_prfReduction H D hD ω)
  have hG2 : Cslib.Crypto.PRF.prfRand D =
      (Cslib.Probability.PMF.uniformOfFintype ((Fin Q → T) × (KH × S))).map
        fun ω => OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty (D ω.2.2) := by
    have hbase := prfRand_eq_map_runLazy D hD
    rw [hbase, uniformOfFintype_map_prod, uniformOfFintype_map_prod]
    have hper : ∀ t : Fin Q → T,
        (Cslib.Probability.PMF.uniformOfFintype (KH × S)).map
          (fun p => OracleComp.runLazy t false 0 LazySampling.Table.empty (D p.2)) =
          (Cslib.Probability.PMF.uniformOfFintype S).map
          fun s => OracleComp.runLazy t false 0 LazySampling.Table.empty (D s) := by
      intro t
      have hswap_t : (fun p : KH × S => OracleComp.runLazy t false 0
            LazySampling.Table.empty (D p.2))
          = (fun q : S × KH => OracleComp.runLazy t false 0 LazySampling.Table.empty
            (D q.1)) ∘ Equiv.prodComm KH S := rfl
      rw [hswap_t, ← PMF.map_comp,
        Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.prodComm KH S)]
      exact uniformOfFintype_map_fst
        fun s => OracleComp.runLazy t false 0 LazySampling.Table.empty (D s)
    simp only [← hper]
  have hdiff : advantage (Cslib.Crypto.PRF.prfRand (prfReduction H D))
      (Cslib.Crypto.PRF.prfRand D) ≤
      winProb (batchCollisionGame H (fun _ => True) (collisionFinder Q D)) := by
    rw [hG1, hG2]
    have h := advantage_le_winProb_of_eq_of_not_bad
      (Cslib.Probability.PMF.uniformOfFintype ((Fin Q → T) × (KH × S)))
      (fun ω => OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty
        (prfReduction H D ω.2))
      (fun ω => OracleComp.runLazy ω.1 false 0 LazySampling.Table.empty (D ω.2.2))
      (fun ω => @decide (∃ x ∈ collisionFinder Q D (ω.1, ω.2.2),
        ∃ y ∈ collisionFinder Q D (ω.1, ω.2.2),
        x ≠ y ∧ True ∧ True ∧ H ω.2.1 x = H ω.2.1 y) (Classical.propDecidable _))
      (by
        intro ω hF
        have hL : collisionFinder Q D (ω.1, ω.2.2) =
            OracleComp.runLazy ω.1 [] 0 LazySampling.Table.empty
              (queryLog [] (D ω.2.2)) := rfl
        simp only [decide_eq_false_iff_not, hL] at hF
        have hnc : ¬ ∃ x ∈ OracleComp.runLazy ω.1 [] 0 LazySampling.Table.empty
            (queryLog [] (D ω.2.2)), ∃ y ∈ OracleComp.runLazy ω.1 [] 0
            LazySampling.Table.empty (queryLog [] (D ω.2.2)),
            x ≠ y ∧ H ω.2.1 x = H ω.2.1 y := by
          intro hcon
          apply hF
          obtain ⟨x, hx, y, hy, hne, heq⟩ := hcon
          exact ⟨x, hx, y, hy, hne, trivial, trivial, heq⟩
        have hemptyM : ∀ m : M, (LazySampling.Table.empty : LazySampling.Table M T) m = none :=
          fun _ => rfl
        exact runLazy_reindex_eq_of_noCollision H ω.2.1 ω.1 Q (D ω.2.2) false
          (hD ω.2.2) [] 0 _ _ (by omega) (fun m h => (h (hemptyM m)).elim)
          (fun x a h => by
            rw [show LazySampling.Table.empty (X := X) (Y := T) x = none from rfl] at h
            cases h)
          (fun m h => (h (hemptyM m)).elim) hnc)
    have hbad : winProb ((Cslib.Probability.PMF.uniformOfFintype
          ((Fin Q → T) × (KH × S))).map
          (fun ω => @decide (∃ x ∈ collisionFinder Q D (ω.1, ω.2.2),
            ∃ y ∈ collisionFinder Q D (ω.1, ω.2.2),
            x ≠ y ∧ True ∧ True ∧ H ω.2.1 x = H ω.2.1 y)
            (Classical.propDecidable _))) =
          winProb (batchCollisionGame H (fun _ => True) (collisionFinder Q D)) := by
      rw [winProb_map_uniform, winProb_batchCollisionGame]
      let e : (Fin Q → T) × (KH × S) ≃ KH × ((Fin Q → T) × S) :=
        { toFun := fun ω => (ω.2.1, (ω.1, ω.2.2))
          invFun := fun ω => (ω.2.1, (ω.1, ω.2.2))
          left_inv := by rintro ⟨_, _, _⟩; rfl
          right_inv := by rintro ⟨_, _, _⟩; rfl }
      rw [Fintype.card_congr e]
      have hcard : (Finset.univ.filter fun ω : (Fin Q → T) × (KH × S) =>
            (fun ω => @decide (∃ x ∈ collisionFinder Q D (ω.1, ω.2.2),
              ∃ y ∈ collisionFinder Q D (ω.1, ω.2.2),
              x ≠ y ∧ True ∧ True ∧ H ω.2.1 x = H ω.2.1 y)
              (Classical.propDecidable _)) ω = true).card
          = (Finset.univ.filter fun kr : KH × ((Fin Q → T) × S) =>
            ∃ x ∈ collisionFinder Q D kr.2, ∃ y ∈ collisionFinder Q D kr.2,
            x ≠ y ∧ (fun _ => True) x ∧ (fun _ => True) y ∧
              H kr.1 x = H kr.1 y).card := by
        refine Finset.card_bij' (fun ω _ => e ω) (fun q _ => e.symm q) ?_ ?_ ?_ ?_
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hω ⊢
          obtain ⟨x, hx, y, hy, hne, heq⟩ := hω
          exact ⟨x, hx, y, hy, hne, heq⟩
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hq ⊢
          obtain ⟨x, hx, y, hy, hne, heq⟩ := hq
          exact ⟨x, hx, y, hy, hne, heq⟩
        · intro ω _
          exact e.left_inv ω
        · intro q _
          exact e.right_inv q
      rw [hcard]
      congr 1
      congr 1
      congr 1
      ext kr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.trans_eq hbad
  linarith [htri, hdiff]

/-- **PRF(UHF) composition** (Boneh and Shoup, Theorem 7.7, inequality (7.19)). Under the
hypotheses of `prfAdvantage_prfUhf_le_batch`, with `Q ≥ 1` and a message `m₀`, the PRF advantage
of `D` against `prfUhf H F` is at most the PRF advantage of `prfReduction H D` against `F` plus
`Q² / 2` times the probability that the pair adversary
`pairOfBatch Q m₀ (collisionFinder Q D)` wins the pair collision experiment for `H`. -/
theorem prfAdvantage_prfUhf_le {KH KF M X T S : Type*} [Fintype KH] [Nonempty KH] [Fintype KF]
    [Nonempty KF] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype T]
    [Nonempty T] [Fintype S] [Nonempty S] (H : KH → M → X) (F : KF → X → T) (Q : ℕ) [NeZero Q]
    (m₀ : M) (D : S → OracleComp M T Bool) (hD : ∀ s, FreeM.IsQueryBounded Q (D s)) :
    prfAdvantage (prfUhf H F) D ≤
      prfAdvantage F (prfReduction H D) +
        (Q : ℝ) ^ 2 / 2 * winProb (pairCollisionGame H (fun _ => True)
          (pairOfBatch Q m₀ (collisionFinder Q D))) := by
  have h720 := prfAdvantage_prfUhf_le_batch H F Q D hD
  have h71 := winProb_batchCollisionGame_le H (fun _ => True) Q m₀ (collisionFinder Q D)
    (length_collisionFinder_le Q D hD)
  linarith [h720, h71]

end Cslib.Crypto.HashThenPRF
