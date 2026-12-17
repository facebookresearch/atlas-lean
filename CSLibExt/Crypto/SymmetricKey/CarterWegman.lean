/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Migration
public import CSLibExt.Crypto.Hash.BoundedUniversalHashing

/-!
# Carter–Wegman one-time MACs

A keyed hash `H` into a finite abelian group is an `ε`-DUF (difference unpredictable) if, under a
uniform key, the hashes of two distinct messages differ by any given value with probability at
most `ε`. It is an `ε`-PUF (pairwise unpredictable) if an adversary that learns the hash of one
message of its choice predicts the hash of a different message with probability at most `ε`.
Adding a uniform pad to an `ε`-DUF gives an `ε`-PUF (Boneh and Shoup, Lemma 7.11), and the MAC
that tags a message with its `ε`-PUF hash is a one-time MAC: a forger with at most one tagging
query, even an unbounded one, forges with probability at most `ε` (Theorem 7.12). So the
Carter–Wegman MAC with a truly random pad, which tags `m` with `H(k₁, m) + k₂`, is an
unconditionally secure one-time MAC.

The MAC is the deterministic MAC with a uniform key, `Framework.Migration.prfMac`, and forgery is
the Framework's `macGame`. A forger may also make no query; it then still needs a message other
than one it could have queried, so the one-time bounds assume at least two messages.

## Main declarations

* `differenceProbability`, `IsDifferenceUnpredictable`: Definition 7.5, in the per-pair form;
  `IsDifferenceUnpredictable.isBoundedUniversal`: every `ε`-DUF is an `ε`-UHF.
  `IsPairwiseUnpredictable.isDifferenceUnpredictable`: every `ε`-PUF is an `ε`-DUF.
* `pairwisePredictionProbability`, `IsPairwiseUnpredictable`: Attack Game 7.5 and
  Definition 7.7.
* `padHash`: the padded hash `H'((k₁, k₂), m) = H(k₁, m) + k₂` of equation (7.32);
  `IsDifferenceUnpredictable.isPairwiseUnpredictable_padHash`: Lemma 7.11.
* `IsPairwiseUnpredictable.macAdvantage_prfMac_le`: Theorem 7.12.
  `macAdvantage_prfMac_padHash_of_queryBounded_zero`: a query-free forger wins with probability
  exactly `1 / |T|`.
* `IsDifferenceUnpredictable.macAdvantage_prfMac_padHash_le`: the Carter–Wegman MAC with a truly
  random pad is a one-time MAC.
* `macStrongGame_prfMac`: for a deterministic MAC the strong forgery experiment, Boneh and Shoup's
  Attack Game 6.1, is the Framework's `macGame`, so the bounds hold for strong forgeries too.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 6.1 (Attack Game 6.1), Section 7.4 (Attack Game 7.3 and Definition 7.5) and
  Section 7.6 (Attack Game 7.5, Definition 7.7, equation (7.32), Lemma 7.11 and Theorem 7.12).
* Mark N. Wegman and J. Lawrence Carter, *New hash functions and their use in authentication and
  set equality*, Journal of Computer and System Sciences 22(3), 1981, 265–279.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework Cslib.Crypto.BoundedUniversalHashing
open Cslib.Crypto.Framework.Migration (prfMac)

open Classical in
/-- **Difference probability under a uniform key.** For a keyed hash `hash` with a finite key
type and digests in an abelian group, the fraction of keys `k` with
`hash k m₁ - hash k m₀ = δ`. On the empty key type the ratio is zero by convention. -/
noncomputable def differenceProbability {Key Msg Digest : Type*} [Fintype Key]
    [AddCommGroup Digest] (hash : Key → Msg → Digest) (m₀ m₁ : Msg) (δ : Digest) : ℝ :=
  ((Finset.univ.filter fun k => hash k m₁ - hash k m₀ = δ).card : ℝ) / Fintype.card Key

/-- **Difference-unpredictable hash** (Boneh and Shoup, Definition 7.5, in its per-pair form). A
keyed hash with a finite key type and digests in an abelian group is an `ε`-DUF if its key type is
nonempty, `ε` is nonnegative, and for all distinct messages `m₀, m₁` and every digest `δ`, a
uniform key gives `hash k m₁ - hash k m₀ = δ` with probability at most `ε`. -/
def IsDifferenceUnpredictable {Key Msg Digest : Type*} [Fintype Key] [AddCommGroup Digest]
    (hash : Key → Msg → Digest) (ε : ℝ) : Prop :=
  Nonempty Key ∧ 0 ≤ ε ∧
    ∀ m₀ m₁ : Msg, m₀ ≠ m₁ → ∀ δ : Digest, differenceProbability hash m₀ m₁ δ ≤ ε

/-- **A difference-unpredictable hash is bounded universal** (Boneh and Shoup, Section 7.4): a
collision is a difference equal to `0`, so an `ε`-DUF is an `ε`-UHF. -/
theorem IsDifferenceUnpredictable.isBoundedUniversal {Key Msg Digest : Type*} [Fintype Key]
    [AddCommGroup Digest] {hash : Key → Msg → Digest} {ε : ℝ}
    (h : IsDifferenceUnpredictable hash ε) : IsBoundedUniversal hash ε := by
  classical
  obtain ⟨hne, hε, hduf⟩ := h
  refine ⟨hne, hε, fun x y hxy => ?_⟩
  have hset : (Finset.univ.filter fun k => hash k x = hash k y) =
      (Finset.univ.filter fun k => hash k y - hash k x = 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sub_eq_zero, eq_comm]
  unfold collisionProbability
  rw [hset]
  exact hduf x y hxy 0

open Classical in
/-- **Success probability of a pairwise prediction** (Boneh and Shoup, Attack Game 7.5, for a
deterministic adversary). The adversary asks for the hash `t₀` of `m₀` under a uniform key `k`,
outputs `guess t₀ = (m₁, t₁)`, and wins if `m₁ ≠ m₀` and `hash k m₁ = t₁`. This is the fraction
of keys for which it wins; on the empty key type it is zero by convention. -/
noncomputable def pairwisePredictionProbability {Key Msg Digest : Type*} [Fintype Key]
    (hash : Key → Msg → Digest) (m₀ : Msg) (guess : Digest → Msg × Digest) : ℝ :=
  ((Finset.univ.filter fun k => (guess (hash k m₀)).1 ≠ m₀ ∧
      hash k (guess (hash k m₀)).1 = (guess (hash k m₀)).2).card : ℝ) / Fintype.card Key

/-- **Pairwise-unpredictable hash** (Boneh and Shoup, Definition 7.7). A keyed hash with a finite
key type is an `ε`-PUF if its key type is nonempty, `ε` is nonnegative, and every adversary that
learns the hash of one message `m₀` of its choice and then outputs a different message with a
guess of its hash wins with probability at most `ε` under a uniform key. The adversaries are
deterministic, a choice of `m₀` and a map `guess` from the answer to the output; a randomized
adversary wins with an average of their probabilities, so this is the bound for all adversaries,
even inefficient ones. -/
def IsPairwiseUnpredictable {Key Msg Digest : Type*} [Fintype Key]
    (hash : Key → Msg → Digest) (ε : ℝ) : Prop :=
  Nonempty Key ∧ 0 ≤ ε ∧
    ∀ (m₀ : Msg) (guess : Digest → Msg × Digest), pairwisePredictionProbability hash m₀ guess ≤ ε

/-- **The padded hash** (Boneh and Shoup, equation (7.32)): with a key `(k₁, k₂)` made of a hash
key and a digest, the message `m` hashes to `hash k₁ m + k₂`. -/
def padHash {Key Msg Digest : Type*} [Add Digest] (hash : Key → Msg → Digest)
    (k : Key × Digest) (m : Msg) : Digest :=
  hash k.1 m + k.2

/-- A correct padded guess is a predicted hash difference: with the answer `t₀ = b + k₂`,
the tag equation `a + k₂ = t₁` says the hashes differ by `t₁ - t₀`. -/
private theorem win_iff_diff {Digest : Type*} [AddCommGroup Digest] (a b k₂ t₁ : Digest) :
    (a + k₂ = t₁) ↔ (a - b = t₁ - (b + k₂)) := by
  constructor
  · intro h
    calc a - b = a + k₂ - (b + k₂) := by abel
      _ = t₁ - (b + k₂) := by rw [h]
  · intro h
    calc a + k₂ = (a - b) + (b + k₂) := by abel
      _ = t₁ := by rw [h, sub_add_cancel]

/-- **A padded difference-unpredictable hash is pairwise unpredictable** (Boneh and Shoup,
Lemma 7.11). If `hash` is an `ε`-DUF with digests in a finite abelian group, then `padHash hash`,
with a uniform key and an independent uniform pad, is an `ε`-PUF: the answer `hash k₁ m₀ + k₂` is
uniform and independent of `k₁`, and a correct guess `t₁` for `m₁` makes `t₁ - t₀` the difference
of the hashes of `m₁` and `m₀`. -/
theorem IsDifferenceUnpredictable.isPairwiseUnpredictable_padHash {Key Msg Digest : Type*}
    [Fintype Key] [Fintype Digest] [AddCommGroup Digest] {hash : Key → Msg → Digest} {ε : ℝ}
    (h : IsDifferenceUnpredictable hash ε) : IsPairwiseUnpredictable (padHash hash) ε := by
  classical
  obtain ⟨hne, hε, hduf⟩ := h
  have hKcard : 0 < Fintype.card Key := Fintype.card_pos_iff.mpr hne
  have hTcard : 0 < Fintype.card Digest := Fintype.card_pos_iff.mpr ⟨0⟩
  have hKpos : (0 : ℝ) < Fintype.card Key := Nat.cast_pos.mpr hKcard
  have hpos : (0 : ℝ) < ((Fintype.card Key * Fintype.card Digest : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos hKcard hTcard)
  refine ⟨⟨(Classical.choice hne, 0)⟩, hε, fun m₀ guess => ?_⟩
  change (((Finset.univ.filter fun k : Key × Digest => (guess (padHash hash k m₀)).1 ≠ m₀ ∧
      padHash hash k (guess (padHash hash k m₀)).1 = (guess (padHash hash k m₀)).2).card : ℝ) /
      Fintype.card (Key × Digest) ≤ ε)
  -- Reindex one hash key's pads by the answer each pad produces.
  have hreindex : ∀ k₁ : Key, (∑ k₂, (if (guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
      hash k₁ (guess (hash k₁ m₀ + k₂)).1 + k₂ = (guess (hash k₁ m₀ + k₂)).2 then
      (1 : ℝ) else 0)) = ∑ t₀, (if (guess t₀).1 ≠ m₀ ∧
      hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0) := by
    intro k₁
    have hpt : ∀ k₂ : Digest, (if (guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
        hash k₁ (guess (hash k₁ m₀ + k₂)).1 + k₂ = (guess (hash k₁ m₀ + k₂)).2 then
        (1 : ℝ) else 0) = (if (guess (Equiv.addLeft (hash k₁ m₀) k₂)).1 ≠ m₀ ∧
        hash k₁ (guess (Equiv.addLeft (hash k₁ m₀) k₂)).1 - hash k₁ m₀ =
          (guess (Equiv.addLeft (hash k₁ m₀) k₂)).2 - Equiv.addLeft (hash k₁ m₀) k₂ then
        (1 : ℝ) else 0) := by
      intro k₂
      have he : Equiv.addLeft (hash k₁ m₀) k₂ = hash k₁ m₀ + k₂ := rfl
      rw [he]
      have hiff : ((guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
          hash k₁ (guess (hash k₁ m₀ + k₂)).1 + k₂ = (guess (hash k₁ m₀ + k₂)).2) ↔
          ((guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
          hash k₁ (guess (hash k₁ m₀ + k₂)).1 - hash k₁ m₀ =
            (guess (hash k₁ m₀ + k₂)).2 - (hash k₁ m₀ + k₂)) := by
        constructor
        · rintro ⟨hn, hw⟩
          exact ⟨hn, (win_iff_diff _ (hash k₁ m₀) _ _).mp hw⟩
        · rintro ⟨hn, hw⟩
          exact ⟨hn, (win_iff_diff _ (hash k₁ m₀) _ _).mpr hw⟩
      simp only [hiff]
    calc (∑ k₂, (if (guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
        hash k₁ (guess (hash k₁ m₀ + k₂)).1 + k₂ = (guess (hash k₁ m₀ + k₂)).2 then
        (1 : ℝ) else 0)) = ∑ k₂, (if (guess (Equiv.addLeft (hash k₁ m₀) k₂)).1 ≠ m₀ ∧
        hash k₁ (guess (Equiv.addLeft (hash k₁ m₀) k₂)).1 - hash k₁ m₀ =
          (guess (Equiv.addLeft (hash k₁ m₀) k₂)).2 - Equiv.addLeft (hash k₁ m₀) k₂ then
        (1 : ℝ) else 0) := Finset.sum_congr rfl (fun k₂ _ => hpt k₂)
      _ = ∑ t₀, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then
          (1 : ℝ) else 0) := Equiv.sum_comp (Equiv.addLeft (hash k₁ m₀)) (fun t₀ =>
          (if (guess t₀).1 ≠ m₀ ∧ hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then
            (1 : ℝ) else 0))
  have hcomm : ∀ f : Key → Digest → ℝ, (∑ k₁, ∑ k₂, f k₁ k₂) = ∑ k₂, ∑ k₁, f k₁ k₂ := by
    intro f
    rw [Finset.sum_comm]
  -- For one fixed answer, the winning hash keys are a difference-predictable set.
  have hper : ∀ t₀ : Digest, (∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
      hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0)) ≤
      ε * Fintype.card Key := by
    intro t₀
    by_cases hm : (guess t₀).1 = m₀
    · have hz : ∀ k₁ : Key, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0) =
          0 := by
        intro k₁
        have hfalse : ¬((guess t₀).1 ≠ m₀ ∧
            hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀) := by
          rintro ⟨hn, -⟩
          exact hn hm
        exact ite_eq_right hfalse
      calc (∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0))
            = ∑ k₁ ∈ Finset.univ, (0 : ℝ) := Finset.sum_congr rfl (fun k₁ _ => hz k₁)
        _ = 0 := Finset.sum_const_zero
        _ ≤ ε * Fintype.card Key := mul_nonneg hε (Nat.cast_nonneg _)
    · have hduf' := hduf m₀ (guess t₀).1 (Ne.symm hm) ((guess t₀).2 - t₀)
      have hcard' : (∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun k₁ => hash k₁ (guess t₀).1 - hash k₁ m₀ =
            (guess t₀).2 - t₀).card : ℝ) := by
        rw [← Finset.sum_boole]
        apply Finset.sum_congr rfl
        intro k₁ _
        have hiff : ((guess t₀).1 ≠ m₀ ∧
            hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀) ↔
            (hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀) :=
          ⟨And.right, fun hd => ⟨hm, hd⟩⟩
        simp only [hiff]
      rw [hcard']
      unfold differenceProbability at hduf'
      have hle := (div_le_iff₀ hKpos).mp hduf'
      exact hle
  have hcard : ((Finset.univ.filter fun k : Key × Digest => (guess (padHash hash k m₀)).1 ≠ m₀ ∧
      padHash hash k (guess (padHash hash k m₀)).1 = (guess (padHash hash k m₀)).2).card : ℝ)
      = ∑ t₀, ∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
        hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0) := by
    rw [← Finset.sum_boole]
    calc (∑ x ∈ Finset.univ, (if (guess (padHash hash x m₀)).1 ≠ m₀ ∧
        padHash hash x (guess (padHash hash x m₀)).1 = (guess (padHash hash x m₀)).2 then
        (1 : ℝ) else 0)) = ∑ k₁, ∑ k₂, (if (guess (hash k₁ m₀ + k₂)).1 ≠ m₀ ∧
        hash k₁ (guess (hash k₁ m₀ + k₂)).1 + k₂ = (guess (hash k₁ m₀ + k₂)).2 then
        (1 : ℝ) else 0) := by
          exact Fintype.sum_prod_type _
      _ = ∑ k₁, ∑ t₀, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun k₁ _ => hreindex k₁)
      _ = ∑ t₀, ∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
          hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0) := hcomm _
  rw [Fintype.card_prod, div_le_iff₀ hpos, Nat.cast_mul, hcard]
  calc (∑ t₀, ∑ k₁, (if (guess t₀).1 ≠ m₀ ∧
      hash k₁ (guess t₀).1 - hash k₁ m₀ = (guess t₀).2 - t₀ then (1 : ℝ) else 0))
      ≤ ∑ t₀ ∈ Finset.univ, (ε * Fintype.card Key) :=
        Finset.sum_le_sum (fun t₀ _ => hper t₀)
    _ = ε * (Fintype.card Key * Fintype.card Digest) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- A 1-bound on a query followed by continuations is pointwise 0-bounds. -/
private theorem isQueryBounded_one_liftBind {X Y α : Type*} {m₀ : X}
    {k : Y → OracleComp X Y α} :
    FreeM.IsQueryBounded 1 (.liftBind m₀ k : OracleComp X Y α) ↔
      ∀ t₀, FreeM.IsQueryBounded 0 (k t₀) := Iff.rfl

/-- A 1-query-bounded oracle computation either stops immediately or asks one query and stops. -/
private theorem queryBounded_one_cases {X Y α : Type*} (c : OracleComp X Y α)
    (hc : FreeM.IsQueryBounded 1 c) :
    (∃ p, c = .pure p) ∨
      (∃ m₀ k, c = .liftBind m₀ k ∧ ∀ t₀, FreeM.IsQueryBounded 0 (k t₀)) := by
  cases c with
  | pure p => exact Or.inl ⟨p, rfl⟩
  | liftBind m₀ k =>
      exact Or.inr ⟨m₀, k, rfl, fun t₀ => isQueryBounded_one_liftBind.mp hc t₀⟩

/-- **A PUF is a DUF** (Boneh and Shoup, Section 7.6.1): an `ε`-PUF into an abelian group is an
`ε`-DUF, with the same `ε`: for `m₁ ≠ m₀`, the adversary that asks for the hash of `m₀` and
guesses its answer plus `δ` for `m₁` wins exactly when the difference is `δ`. -/
theorem IsPairwiseUnpredictable.isDifferenceUnpredictable {Key Msg Digest : Type*}
    [Fintype Key] [AddCommGroup Digest] {hash : Key → Msg → Digest} {ε : ℝ}
    (h : IsPairwiseUnpredictable hash ε) : IsDifferenceUnpredictable hash ε := by
  obtain ⟨hne, hε, hbound⟩ := h
  refine ⟨hne, hε, fun m₀ m₁ hne' δ => ?_⟩
  have hle := hbound m₀ (fun t₀ => (m₁, t₀ + δ))
  have heq : pairwisePredictionProbability hash m₀ (fun t₀ => (m₁, t₀ + δ)) =
      differenceProbability hash m₀ m₁ δ := by
    unfold pairwisePredictionProbability differenceProbability
    congr 1
    congr 1
    congr 1
    classical
    apply Finset.filter_congr
    intro k _
    constructor
    · intro hcon
      have h2 : hash k m₁ = hash k m₀ + δ := hcon.2
      rw [h2, add_sub_cancel_left]
    · intro hdiff
      refine ⟨?_, ?_⟩
      · exact Ne.symm hne'
      · have hgoal : hash k m₁ = hash k m₀ + δ := by
          rw [← hdiff, add_comm (hash k m₀) (hash k m₁ - hash k m₀), sub_add_cancel]
        exact hgoal
  rw [heq] at hle
  exact hle

/-- **A pairwise-unpredictable hash is a one-time MAC** (Boneh and Shoup, Theorem 7.12). Let
`hash` be an `ε`-PUF on a message type with at least two elements, and let the MAC tag `m` with
`hash k m` under a uniform key `k` and verify by recomputing the tag (`Framework.Migration.prfMac`).
Every forger making at most one tagging query, with any coins, outputs a valid tag on a message it
did not query with probability at most `ε`. -/
theorem IsPairwiseUnpredictable.macAdvantage_prfMac_le {Key Msg Digest R : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Msg] [Nontrivial Msg] [DecidableEq Digest]
    {hash : Key → Msg → Digest} {ε : ℝ} (h : IsPairwiseUnpredictable hash ε)
    (A : MACForger Msg Digest R) (hA : A.QueryBounded 1) :
    macAdvantage (prfMac hash) A ≤ ε := by
  obtain ⟨_hne, _hε, hpuf⟩ := h
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify]
  rw [PMF.bind_comm]
  obtain ⟨r, _hr, hle⟩ :=
    Cslib.Probability.PMF.exists_mem_support_bind_apply_le A.coins _ true
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans ?_
  obtain (⟨p, hp⟩ | ⟨m₀, cont, hlm, hk⟩) := queryBounded_one_cases (A.forge r) (hA r)
  · -- The forger asks no query: predict its constant output.
    rw [hp]
    have hppure : ∀ k : Key, (OracleComp.evalLog (fun m => PMF.pure (hash k m))
        (.pure p)).map
        (fun q => decide (q.1.2 = hash k q.1.1) && decide (q.1.1 ∉ q.2.map Prod.fst))
        = PMF.pure (decide (p.2 = hash k p.1)) := by
      intro k
      rw [OracleComp.evalLog_pure_comp, PMF.pure_map]
      congr 1
      change (decide (p.2 = hash k p.1) &&
        decide (p.1 ∉ ([] : List (Msg × Digest)).map Prod.fst)) = decide (p.2 = hash k p.1)
      simp
    simp only [hppure]
    change winProb ((Cslib.Probability.PMF.uniformOfFintype Key).map
      fun k => decide (p.2 = hash k p.1)) ≤ ε
    rw [winProb_map_uniform]
    change (((Finset.univ.filter fun k => decide (p.2 = hash k p.1) = true).card : ℝ) /
      Fintype.card Key ≤ ε)
    obtain ⟨m₀', hm₀'⟩ := exists_ne p.1
    have hcard : (Finset.univ.filter fun k => decide (p.2 = hash k p.1) = true) =
        (Finset.univ.filter fun k => ((fun _ : Digest => p) (hash k m₀')).1 ≠ m₀' ∧
          hash k ((fun _ : Digest => p) (hash k m₀')).1 =
            ((fun _ : Digest => p) (hash k m₀')).2) := by
      apply Finset.filter_congr
      intro k _
      simp only [decide_eq_true_eq]
      constructor
      · intro hcon
        exact ⟨Ne.symm hm₀', hcon.symm⟩
      · intro hcon
        exact hcon.2.symm
    rw [hcard]
    have hle := hpuf m₀' (fun _ => p)
    unfold pairwisePredictionProbability at hle
    rw [Finset.filter_congr_decidable] at hle
    exact hle
  · -- The forger asks one query: its continuation is the pairwise prediction.
    rw [hlm]
    have hex : ∀ t₀, ∃ q : Msg × Digest, cont t₀ = .pure q := fun t₀ =>
      let ⟨q, hq, _⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero (hk t₀)
      ⟨q, hq⟩
    choose guess hguess using hex
    have hrun : ∀ O : Msg → Digest, OracleComp.run O (.liftBind m₀ cont) = guess (O m₀) := by
      intro O
      simp only [OracleComp.run, hguess]
    have hqueries : ∀ O : Msg → Digest, OracleComp.queries O (.liftBind m₀ cont) = [m₀] := by
      intro O
      simp only [OracleComp.queries, hguess]
    have hquery : ∀ k : Key, (OracleComp.evalLog (fun m => PMF.pure (hash k m))
        (.liftBind m₀ cont)).map
        (fun q => decide (q.1.2 = hash k q.1.1) && decide (q.1.1 ∉ q.2.map Prod.fst))
        = PMF.pure (decide ((guess (hash k m₀)).2 = hash k (guess (hash k m₀)).1) &&
          decide ((guess (hash k m₀)).1 ≠ m₀)) := by
      intro k
      rw [OracleComp.evalLog_pure_comp, PMF.pure_map, hrun, hqueries]
      congr 1
      change (decide ((guess (hash k m₀)).2 = hash k (guess (hash k m₀)).1) &&
        decide ((guess (hash k m₀)).1 ∉ ([m₀].map fun x => (x, hash k x)).map Prod.fst)) =
        (decide ((guess (hash k m₀)).2 = hash k (guess (hash k m₀)).1) &&
          decide ((guess (hash k m₀)).1 ≠ m₀))
      have hfst : (Prod.fst ∘ fun x => (x, hash k x)) = id := rfl
      simp only [List.map_map, hfst, List.map_id, List.mem_singleton]
    simp only [hquery]
    change winProb ((Cslib.Probability.PMF.uniformOfFintype Key).map
      fun k => decide ((guess (hash k m₀)).2 = hash k (guess (hash k m₀)).1) &&
        decide ((guess (hash k m₀)).1 ≠ m₀)) ≤ ε
    rw [winProb_map_uniform]
    change (((Finset.univ.filter fun k => (decide ((guess (hash k m₀)).2 =
        hash k (guess (hash k m₀)).1) && decide ((guess (hash k m₀)).1 ≠ m₀)) = true).card : ℝ) /
      Fintype.card Key ≤ ε)
    have hcard : (Finset.univ.filter fun k => (decide ((guess (hash k m₀)).2 =
        hash k (guess (hash k m₀)).1) && decide ((guess (hash k m₀)).1 ≠ m₀)) = true) =
        (Finset.univ.filter fun k => (guess (hash k m₀)).1 ≠ m₀ ∧
          hash k (guess (hash k m₀)).1 = (guess (hash k m₀)).2) := by
      apply Finset.filter_congr
      intro k _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2.symm, h1⟩
    rw [hcard]
    have hle := hpuf m₀ guess
    unfold pairwisePredictionProbability at hle
    rw [Finset.filter_congr_decidable] at hle
    exact hle

/-- **The Carter–Wegman one-time MAC** (Boneh and Shoup, Section 7.6.3). Let `hash` be an `ε`-DUF
with digests in a finite abelian group, on a message type with at least two elements. The MAC with
a uniform key `(k₁, k₂)` that tags `m` with `hash k₁ m + k₂`, the Carter–Wegman MAC with a truly
random pad, is an unconditionally secure one-time MAC: every forger making at most one tagging
query, with any coins, forges with probability at most `ε`. -/
theorem IsDifferenceUnpredictable.macAdvantage_prfMac_padHash_le {Key Msg Digest R : Type*}
    [Fintype Key] [Nonempty Key] [Fintype Digest] [AddCommGroup Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Nontrivial Msg] {hash : Key → Msg → Digest} {ε : ℝ}
    (h : IsDifferenceUnpredictable hash ε) (A : MACForger Msg Digest R)
    (hA : A.QueryBounded 1) :
    macAdvantage (prfMac (padHash hash)) A ≤ ε := by
  exact IsPairwiseUnpredictable.macAdvantage_prfMac_le
    h.isPairwiseUnpredictable_padHash A hA

/-- Win probability of a uniform key followed by a pure outcome: the fraction of keys
passing the test. -/
private theorem winProb_bind_pure_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → Bool) :
    winProb ((Cslib.Probability.PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (g ω)) =
      ((Finset.univ.filter fun ω => g ω = true).card : ℝ) / Fintype.card Ω := by
  have h : ((Cslib.Probability.PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (g ω)) =
      (Cslib.Probability.PMF.uniformOfFintype Ω).map g :=
    PMF.bind_pure_comp g _
  rw [h, winProb_map_uniform]

/-- Win probability of a mixture with a constant branch probability: if every branch of a bind
wins with probability `c`, so does the mixture. -/
private theorem winProb_bind_eq_of_forall_eq {α : Type*} (μ : PMF α) (H : α → PMF Bool)
    {c : ℝ} (hα : Nonempty α) (h : ∀ x, winProb (H x) = c) :
    winProb (μ.bind H) = c := by
  obtain ⟨x₀⟩ := hα
  have hc : 0 ≤ c := by
    rw [← h x₀]
    exact winProb_nonneg _
  have hH : ∀ x, H x true = ENNReal.ofReal c := fun x => by
    rw [← h x]
    change H x true = ENNReal.ofReal (H x true).toReal
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  change ((μ.bind H) true).toReal = c
  rw [PMF.bind_apply]
  simp only [hH, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_ofReal hc]

/-- **A forger without queries wins with probability `1 / |T|`** against the padded MAC
`prfMac (padHash hash)`, whose key is a uniform hash key with an independent uniform pad and
whose digests form a finite abelian group `T`, for every hash: the pad makes the tag of each
message uniform. -/
theorem macAdvantage_prfMac_padHash_of_queryBounded_zero {Key Msg Digest R : Type*}
    [Fintype Key] [Nonempty Key] [Fintype Digest] [AddCommGroup Digest] [DecidableEq Digest]
    [DecidableEq Msg] (hash : Key → Msg → Digest) (A : MACForger Msg Digest R)
    (hA : A.QueryBounded 0) :
    macAdvantage (prfMac (padHash hash)) A = 1 / Fintype.card Digest := by
  have hpure : ∀ r, ∃ x : Msg × Digest, A.forge r = .pure x := fun r => by
    have h0 : FreeM.IsQueryBoundedWith (fun _ _ => True) 0 (A.forge r) := hA r
    obtain ⟨x, hx, -⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero h0
    exact ⟨x, hx⟩
  choose f hf using hpure
  have hgame : ∀ (k : Key × Digest) (r : R),
      ((OracleComp.evalLog (fun m => PMF.pure (padHash hash k m)) (A.forge r)).map fun p =>
        decide (p.1.2 = padHash hash k p.1.1) && decide (p.1.1 ∉ p.2.map Prod.fst)) =
      PMF.pure (decide ((f r).2 = padHash hash k (f r).1)) := fun k r => by
    rw [hf r, OracleComp.evalLog_pure, PMF.pure_map]
    congr 1
    simp
  simp only [macAdvantage, macGame, prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, hgame]
  rw [PMF.bind_comm]
  obtain ⟨r₀, -⟩ := A.coins.support_nonempty
  refine winProb_bind_eq_of_forall_eq _ _ ⟨r₀⟩ ?_
  intro r
  rw [winProb_bind_pure_uniform]
  change ((Finset.univ.filter (fun k : Key × Digest =>
    decide ((f r).2 = padHash hash k (f r).1) = true)).card : ℝ) /
      Fintype.card (Key × Digest) = 1 / Fintype.card Digest
  have hfilter : Finset.univ.filter (fun k : Key × Digest =>
      decide ((f r).2 = padHash hash k (f r).1) = true) =
      Finset.univ.filter (fun k : Key × Digest => k.2 = (f r).2 - hash k.1 (f r).1) := by
    apply Finset.filter_congr
    intro k _
    simp only [decide_eq_true_eq]
    simp only [padHash]
    constructor
    · intro h
      rw [h, add_sub_cancel_left]
    · intro h
      rw [h, add_comm (hash k.1 (f r).1), sub_add_cancel]
  have hmap : Finset.univ.filter (fun k : Key × Digest => k.2 = (f r).2 - hash k.1 (f r).1) =
      Finset.map ⟨fun k1 : Key => (k1, (f r).2 - hash k1 (f r).1),
        fun a b h => congrArg Prod.fst h⟩ Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hk⟩
      exact ⟨k.1, Finset.mem_univ k.1, Prod.ext rfl hk.symm⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨Finset.mem_univ _, rfl⟩
  rw [hfilter, hmap, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have hK : (Fintype.card Key : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)
  have hD : (Fintype.card Digest : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Fintype.card_pos_iff.mpr inferInstance)
  push_cast
  field_simp

/-- **Strong and weak forgeries agree for a deterministic MAC.** For the MAC under a uniform key
(`Framework.Migration.prfMac`) that tags `m` with `F k m` and verifies by recomputing the tag,
the strong forgery experiment `macStrongGame`, Boneh and Shoup's Attack Game 6.1, equals
`macGame`: a valid pair on a queried message repeats the oracle's answer. For every key
generation this is `EncryptThenMac.macStrongGame_detMac`. -/
theorem macStrongGame_prfMac {Key Msg Digest R : Type*} [Fintype Key] [Nonempty Key]
    [DecidableEq Msg] [DecidableEq Digest] (F : Key → Msg → Digest)
    (A : MACForger Msg Digest R) :
    macStrongGame (prfMac F) A = macGame (prfMac F) A := by
  exact EncryptThenMac.macStrongGame_detMac _ _ _

end Cslib.Crypto.CarterWegman
