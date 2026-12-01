/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.PolynomialHashing
public import CSLibExt.Crypto.SymmetricKey.HashThenPRF

/-!
# Tests for PRF(UHF) composition

* **The composition is equation (7.18)**, by definition.
* **The wrappers.** The distinguisher that compares the answers to two messages makes two queries,
  and so does its PRF adversary. Its query log and the list of the collision finder are the two
  messages.
* **Lemma 7.1 is tight.** A list adversary that always outputs two colliding messages wins the
  batch experiment with probability `1`, and the pair adversary for `Q = 2` wins with probability
  `1 / 2`, so `1 = 2² / 2 · 1 / 2`. Its length bound is needed: the pair adversary for `Q = 2`
  never sees a collision at the third entry of a list.
* **Few queries, no collision term.** With no query, (7.20) bounds the PRF advantage against the
  composition by the PRF advantage of the PRF adversary alone; with one query, (7.19) does.
* **The collision term is needed.** With a hash function that has a single digest and a truly
  random function as the keyed function, the distinguisher that compares the answers to `false`
  and `true` has PRF advantage `1 / 2` against the composition, while every PRF adversary has
  advantage `0` against the keyed function; the collision finder then always wins. The query
  bound of (7.20) is needed: with a tape of one answer, the collision finder of the same
  distinguisher runs out of answers and outputs no list entry.
* **Statistical universal hashing.** The polynomial hash, which is `ℓ / |F|`-bounded universal,
  resists every pair adversary up to `ℓ / |F|`, and (7.19) then bounds the PRF advantage against
  its composition by the PRF advantage of the PRF adversary plus `Q² / 2 · ℓ / |F|`.
-/

@[expose] public section

namespace Cslib.Crypto.HashThenPRF.Tests

open Cslib.Crypto.Framework Cslib.Crypto.UniversalHashing Cslib.Crypto.HashThenPRF
open Cslib.Crypto.BoundedUniversalHashing Cslib.Crypto.PolynomialHashing
open Cslib.Crypto.PRF (prfAdvantage prfReal)

/-- A game mapping uniform coins through `g` wins with probability `1` when `g` is constantly
`true`. -/
private theorem winProb_map_uniform_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → Bool) (h : ∀ ω ∈ (Finset.univ : Finset Ω), g ω = true) :
    winProb ((Cslib.Probability.PMF.uniformOfFintype Ω).map g) = 1 := by
  rw [winProb_map_uniform]
  have hfilter : (Finset.univ.filter fun ω => g ω = true) = Finset.univ :=
    Finset.filter_true_of_mem h
  rw [hfilter, Finset.card_univ]
  refine div_self ?_
  exact_mod_cast Fintype.card_pos.ne'

/-- A game mapping uniform coins through `g` wins with probability `0` when `g` is constantly
`false`. -/
private theorem winProb_map_uniform_eq_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → Bool) (h : ∀ ω ∈ (Finset.univ : Finset Ω), g ω = false) :
    winProb ((Cslib.Probability.PMF.uniformOfFintype Ω).map g) = 0 := by
  rw [winProb_map_uniform]
  have hfilter : (Finset.univ.filter fun ω => g ω = true) = ∅ :=
    Finset.filter_false_of_mem fun ω hω => by rw [h ω hω]; decide
  rw [hfilter, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Comparing two answers.** The distinguisher without coins that queries `m₀`, then `m₁`, and
outputs whether the two answers agree (Boneh and Shoup's argument, after Theorem 7.7, that the
hash function must be universal). -/
def equalAnswers {M T : Type*} [DecidableEq T] (m₀ m₁ : M) (_ : Unit) : OracleComp M T Bool :=
  .liftBind m₀ fun t₀ => .liftBind m₁ fun t₁ => .pure (decide (t₀ = t₁))

/-- A hash function on `Bool` with a single digest. -/
def constHash (_ : Unit) (_ : Bool) : Unit := ()

/-- **A truly random function as a keyed function.** The key is a function `Unit → Bool` and the
keyed function evaluates it. -/
def evalKey (k : Unit → Bool) (x : Unit) : Bool := k x

/-- A hash function on `Fin 3` under which `1` and `2` collide and `0` collides with neither. -/
def isZeroHash (_ : Unit) (m : Fin 3) : Bool := decide (m = 0)

/-- **The composition is equation (7.18).** -/
theorem prfUhf_apply {KH KF M X T : Type*} (H : KH → M → X) (F : KF → X → T) (k₁ : KH)
    (k₂ : KF) (m : M) : prfUhf H F (k₁, k₂) m = F k₂ (H k₁ m) := by
  rfl

/-- The comparing distinguisher makes two queries. -/
theorem isQueryBounded_equalAnswers {M T : Type*} [DecidableEq T] (m₀ m₁ : M) :
    FreeM.IsQueryBounded 2 (equalAnswers (T := T) m₀ m₁ ()) := by
  intro t₀ t₁
  trivial

/-- The PRF adversary built from the comparing distinguisher makes two queries. -/
theorem isQueryBounded_prfReduction_equalAnswers {KH M X T : Type*} [DecidableEq T]
    (H : KH → M → X) (m₀ m₁ : M) (ω : KH × Unit) :
    FreeM.IsQueryBounded 2 (prfReduction H (equalAnswers (T := T) m₀ m₁) ω) := by
  exact isQueryBounded_prfReduction H _ (fun _ => isQueryBounded_equalAnswers _ _) _

/-- The query log of the comparing distinguisher lists its two messages. -/
theorem run_queryLog_equalAnswers {M T : Type*} [DecidableEq T] (m₀ m₁ : M) (O : M → T) :
    (queryLog [] (equalAnswers m₀ m₁ ())).run O = [m₀, m₁] := by
  rw [run_queryLog]
  rfl

/-- The collision finder built from the comparing distinguisher outputs its two messages, for
every tape. -/
theorem collisionFinder_equalAnswers {M T : Type*} [DecidableEq M] [DecidableEq T] (m₀ m₁ : M)
    (ω : (Fin 2 → T) × Unit) : collisionFinder 2 (equalAnswers m₀ m₁) ω = [m₀, m₁] := by
  obtain ⟨t, s⟩ := ω
  cases s
  show OracleComp.runLazy t [] (0 : ℕ)
    Cslib.Crypto.Framework.LazySampling.Table.empty
    (queryLog [] (equalAnswers m₀ m₁ ())) = [m₀, m₁]
  simp only [equalAnswers, queryLog]
  have h0 : (0 : ℕ) < 2 := by decide
  have hp0 : (Cslib.Crypto.Framework.LazySampling.Table.empty : M → Option T) m₀ =
      none := rfl
  rw [OracleComp.runLazy_liftBind_of_none _ _ h0 _ hp0]
  by_cases h : m₁ = m₀
  · subst h
    rw [OracleComp.runLazy_liftBind_of_some _ _ _ _ (Function.update_self _ _ _)]
    rfl
  · have h1 : (0 : ℕ) + 1 < 2 := by decide
    have hp1 : Function.update
        (Cslib.Crypto.Framework.LazySampling.Table.empty : M → Option T) m₀
        (some (t ⟨0, h0⟩)) m₁ = none :=
      (Function.update_of_ne h _ _).trans rfl
    rw [OracleComp.runLazy_liftBind_of_none _ _ h1 _ hp1]
    rfl

/-- The collision finder built from the comparing distinguisher outputs at most two messages. -/
theorem length_collisionFinder_equalAnswers_le {M T : Type*} [DecidableEq M] [DecidableEq T]
    (m₀ m₁ : M) (ω : (Fin 2 → T) × Unit) :
    (collisionFinder 2 (equalAnswers m₀ m₁) ω).length ≤ 2 := by
  exact length_collisionFinder_le 2 _ (fun _ => isQueryBounded_equalAnswers _ _) _

/-- Lemma 7.1 for the list adversary that always outputs `[false, true]`. -/
theorem winProb_batchCollisionGame_constHash_le :
    winProb (batchCollisionGame constHash (fun _ => True) fun _ : Unit => [false, true]) ≤
      (2 : ℝ) ^ 2 / 2 * winProb (pairCollisionGame constHash (fun _ => True)
        (pairOfBatch 2 false fun _ : Unit => [false, true])) := by
  exact winProb_batchCollisionGame_le constHash _ 2 false
    (fun _ : Unit => [false, true]) fun _ => le_refl 2

/-- The list `[false, true]` always collides under the single-digest hash. -/
theorem winProb_batchCollisionGame_constHash :
    winProb (batchCollisionGame constHash (fun _ => True) fun _ : Unit => [false, true]) = 1 := by
  rw [batchCollisionGame]
  apply winProb_map_uniform_eq_one
  intro ω _
  obtain ⟨k, r⟩ := ω
  exact @decide_eq_true (∃ x ∈ [false, true], ∃ y ∈ [false, true],
    x ≠ y ∧ True ∧ True ∧ constHash k x = constHash k y) ?_ ⟨false, by simp,
    true, by simp, by decide, trivial, trivial, rfl⟩

/-- **Lemma 7.1 is tight.** The pair adversary picks one of the two orders of the colliding pair
with probability `1 / 2`, so `Q² / 2` times its success probability is `1`. -/
theorem winProb_pairCollisionGame_pairOfBatch_constHash :
    winProb (pairCollisionGame constHash (fun _ => True)
      (pairOfBatch 2 false fun _ : Unit => [false, true])) = 1 / 2 := by
  rw [pairCollisionGame, batchCollisionGame, winProb_map_uniform,
    Finset.filter_congr (q := fun ω : Unit × (Unit × Fin 2 × Fin 2) =>
      (match ω with
        | (k, r) => decide (∃ x ∈
          [(pairOfBatch 2 false (fun _ : Unit => [false, true]) r).1,
            (pairOfBatch 2 false (fun _ : Unit => [false, true]) r).2],
          ∃ y ∈ [(pairOfBatch 2 false (fun _ : Unit => [false, true]) r).1,
            (pairOfBatch 2 false (fun _ : Unit => [false, true]) r).2],
          x ≠ y ∧ True ∧ True ∧ constHash k x = constHash k y)) = true)
    (fun x _ => ?_)]
  swap
  · obtain ⟨k, r⟩ := x
    simp only []
  have hcard : (Finset.univ.filter fun ω : Unit × (Unit × Fin 2 × Fin 2) =>
      (match ω with
        | (k, r) => decide (∃ x ∈
          [(pairOfBatch 2 false (fun _ : Unit => [false, true]) r).1,
            (pairOfBatch 2 false (fun _ : Unit => [false, true]) r).2],
          ∃ y ∈ [(pairOfBatch 2 false (fun _ : Unit => [false, true]) r).1,
            (pairOfBatch 2 false (fun _ : Unit => [false, true]) r).2],
          x ≠ y ∧ True ∧ True ∧ constHash k x = constHash k y)) = true).card =
      2 := by
    decide
  rw [hcard]
  have hcard2 : Fintype.card (Unit × (Unit × Fin 2 × Fin 2)) = 4 := by decide
  rw [hcard2]
  norm_num

/-- **The length bound of Lemma 7.1 is needed.** The list `[0, 1, 2]` always contains the
colliding pair `1, 2`, but the pair adversary for `Q = 2` only reads the first two entries, which
never collide. -/
theorem not_winProb_batchCollisionGame_isZeroHash_le :
    ¬ winProb (batchCollisionGame isZeroHash (fun _ => True) fun _ : Unit => [0, 1, 2]) ≤
      (2 : ℝ) ^ 2 / 2 * winProb (pairCollisionGame isZeroHash (fun _ => True)
        (pairOfBatch 2 0 fun _ : Unit => [0, 1, 2])) := by
  have hL : winProb (batchCollisionGame isZeroHash (fun _ => True)
      fun _ : Unit => [0, 1, 2]) = 1 := by
    rw [batchCollisionGame]
    apply winProb_map_uniform_eq_one
    intro ω _
    obtain ⟨k, r⟩ := ω
    exact @decide_eq_true (∃ x ∈ [0, 1, 2], ∃ y ∈ [0, 1, 2],
      x ≠ y ∧ True ∧ True ∧ isZeroHash k x = isZeroHash k y) ?_ ⟨1, by simp,
      2, by simp, by decide, trivial, trivial, rfl⟩
  have hR : winProb (pairCollisionGame isZeroHash (fun _ => True)
      (pairOfBatch 2 0 fun _ : Unit => [0, 1, 2])) = 0 := by
    rw [pairCollisionGame, batchCollisionGame]
    apply winProb_map_uniform_eq_zero
    intro ω _
    obtain ⟨k, r⟩ := ω
    exact @decide_eq_false (∃ x ∈
        [(pairOfBatch 2 0 (fun _ : Unit => [0, 1, 2]) r).1,
          (pairOfBatch 2 0 (fun _ : Unit => [0, 1, 2]) r).2],
        ∃ y ∈ [(pairOfBatch 2 0 (fun _ : Unit => [0, 1, 2]) r).1,
          (pairOfBatch 2 0 (fun _ : Unit => [0, 1, 2]) r).2],
        x ≠ y ∧ True ∧ True ∧ isZeroHash k x = isZeroHash k y) ?_ (by
      obtain ⟨r, i, j⟩ := r
      cases r
      cases k
      revert i j
      decide)
  intro h
  rw [hL, hR] at h
  norm_num at h

/-- **No query, no collision term** ((7.20) with `Q = 0`). -/
theorem prfAdvantage_prfUhf_le_of_queryBounded_zero {KH KF M X T S : Type*} [Fintype KH]
    [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype M] [DecidableEq M] [Fintype X]
    [DecidableEq X] [Fintype T] [Nonempty T] [Fintype S] [Nonempty S] (H : KH → M → X)
    (F : KF → X → T) (D : S → OracleComp M T Bool) (hD : ∀ s, FreeM.IsQueryBounded 0 (D s)) :
    prfAdvantage (prfUhf H F) D ≤ prfAdvantage F (prfReduction H D) := by
  have h := prfAdvantage_prfUhf_le_batch H F 0 D hD
  have h0 : winProb (batchCollisionGame H (fun _ => True)
      (collisionFinder 0 D)) = 0 := by
    rw [batchCollisionGame]
    apply winProb_map_uniform_eq_zero
    intro ω _
    obtain ⟨k, r⟩ := ω
    exact @decide_eq_false (∃ x ∈ collisionFinder 0 D r,
      ∃ y ∈ collisionFinder 0 D r,
      x ≠ y ∧ True ∧ True ∧ H k x = H k y) ?_ (by
        have hempty : collisionFinder 0 D r = [] :=
          List.length_eq_zero_iff.mp
            (Nat.le_zero.mp (length_collisionFinder_le 0 D hD r))
        rintro ⟨x, hx, -⟩
        rw [hempty] at hx
        simp at hx)
  rw [h0, add_zero] at h
  exact h

/-- **One query cannot exploit collisions** ((7.19) with `Q = 1`): the pair adversary outputs the
same entry twice. -/
theorem prfAdvantage_prfUhf_le_of_queryBounded_one {KH KF M X T S : Type*} [Fintype KH]
    [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype M] [DecidableEq M] [Fintype X]
    [DecidableEq X] [Fintype T] [Nonempty T] [Fintype S] [Nonempty S] (H : KH → M → X)
    (F : KF → X → T) (m₀ : M) (D : S → OracleComp M T Bool)
    (hD : ∀ s, FreeM.IsQueryBounded 1 (D s)) :
    prfAdvantage (prfUhf H F) D ≤ prfAdvantage F (prfReduction H D) := by
  have h := prfAdvantage_prfUhf_le H F 1 m₀ D hD
  have h0 : winProb (pairCollisionGame H (fun _ => True)
      (pairOfBatch 1 m₀ (collisionFinder 1 D))) = 0 := by
    rw [pairCollisionGame, batchCollisionGame]
    apply winProb_map_uniform_eq_zero
    intro ω _
    obtain ⟨k, r⟩ := ω
    exact @decide_eq_false (∃ x ∈
        [((collisionFinder 1 D) r.1).getD (r.2.1 : ℕ) m₀,
          ((collisionFinder 1 D) r.1).getD (r.2.2 : ℕ) m₀],
        ∃ y ∈ [((collisionFinder 1 D) r.1).getD (r.2.1 : ℕ) m₀,
          ((collisionFinder 1 D) r.1).getD (r.2.2 : ℕ) m₀],
        x ≠ y ∧ True ∧ True ∧ H k x = H k y) ?_ (by
      have hij : r.2.1 = r.2.2 := Subsingleton.elim _ _
      have hab : ((collisionFinder 1 D) r.1).getD (r.2.1 : ℕ) m₀ =
          ((collisionFinder 1 D) r.1).getD (r.2.2 : ℕ) m₀ := by rw [hij]
      rintro ⟨x, hx, y, hy, hne, -, -, -⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · rw [hab] at hne
        exact hne rfl
      · rw [← hab] at hne
        exact hne rfl
      · exact hne rfl)
  rw [h0, mul_zero, add_zero] at h
  exact h

/-- In the real world, the composition with the single-digest hash answers both queries alike, as
the real world of the PRF adversary shows. -/
theorem winProb_prfReal_prfUhf_constHash :
    winProb (prfReal (prfUhf constHash evalKey) (equalAnswers false true)) = 1 := by
  rw [prfReal_prfUhf, prfReal]
  apply winProb_map_uniform_eq_one
  intro ω _
  obtain ⟨k, s⟩ := ω
  obtain ⟨k₁, s⟩ := s
  cases k₁
  cases s
  simp only [prfReduction, OracleComp.reindex, equalAnswers, OracleComp.run, evalKey,
    constHash]
  rfl

/-- The comparing distinguisher has PRF advantage `1 / 2` against the composition with the
single-digest hash: a random function on `Bool` gives `false` and `true` equal values with
probability `1 / 2`. -/
theorem prfAdvantage_prfUhf_constHash :
    prfAdvantage (prfUhf constHash evalKey) (equalAnswers false true) = 1 / 2 := by
  have hreal : (prfReal (prfUhf constHash evalKey) (equalAnswers false true)
      true).toReal = 1 :=
    winProb_prfReal_prfUhf_constHash
  have hrand : (Cslib.Crypto.PRF.prfRand (equalAnswers (T := Bool) false true)
      true).toReal = 1 / 2 := by
    show winProb (Cslib.Crypto.PRF.prfRand
      (equalAnswers (T := Bool) false true)) = 1 / 2
    rw [Cslib.Crypto.PRF.prfRand, winProb_map_uniform,
      Finset.filter_congr (q := fun ω : (Bool → Bool) × Unit =>
        (equalAnswers (T := Bool) false true ω.2).run ω.1 = true)
      (fun x _ => ?_)]
    swap
    · exact Iff.rfl
    have hcard : (Finset.univ.filter fun ω : (Bool → Bool) × Unit =>
        (equalAnswers (T := Bool) false true ω.2).run ω.1 = true).card = 2 := by
      decide
    rw [hcard]
    have hcard2 : Fintype.card ((Bool → Bool) × Unit) = 4 := by decide
    rw [hcard2]
    norm_num
  rw [prfAdvantage, hreal, hrand]
  norm_num

/-- A truly random function has PRF advantage `0` against every distinguisher. -/
theorem prfAdvantage_evalKey {S : Type*} [Fintype S] [Nonempty S]
    (D : S → OracleComp Unit Bool Bool) : prfAdvantage evalKey D = 0 := by
  have h : prfReal evalKey D = Cslib.Crypto.PRF.prfRand D := rfl
  rw [prfAdvantage, h, sub_self, abs_zero]

/-- **The collision term is needed.** Without it, (7.20) would fail for the composition with the
single-digest hash. -/
theorem not_prfAdvantage_prfUhf_constHash_le :
    ¬ prfAdvantage (prfUhf constHash evalKey) (equalAnswers false true) ≤
      prfAdvantage evalKey (prfReduction constHash (equalAnswers false true)) := by
  rw [prfAdvantage_prfUhf_constHash, prfAdvantage_evalKey]
  norm_num

/-- Against the single-digest hash, the collision finder always wins the batch experiment. -/
theorem winProb_batchCollisionGame_collisionFinder_constHash :
    winProb (batchCollisionGame constHash (fun _ => True)
      (collisionFinder 2 (equalAnswers (T := Bool) false true))) = 1 := by
  have hfun : collisionFinder 2 (equalAnswers (T := Bool) false true) =
      fun _ => [false, true] :=
    funext fun ω => collisionFinder_equalAnswers false true ω
  rw [hfun, batchCollisionGame]
  apply winProb_map_uniform_eq_one
  intro ω _
  obtain ⟨k, r⟩ := ω
  exact @decide_eq_true (∃ x ∈ [false, true], ∃ y ∈ [false, true],
    x ≠ y ∧ True ∧ True ∧ constHash k x = constHash k y) ?_ ⟨false, by simp,
    true, by simp, by decide, trivial, trivial, rfl⟩

/-- **The query bound of (7.20) is needed.** The comparing distinguisher makes two queries; with
a tape of one answer its collision finder outputs the empty list, and the bound fails. -/
theorem not_prfAdvantage_prfUhf_constHash_le_batch_one :
    ¬ prfAdvantage (prfUhf constHash evalKey) (equalAnswers false true) ≤
      prfAdvantage evalKey (prfReduction constHash (equalAnswers false true)) +
        winProb (batchCollisionGame constHash (fun _ => True)
          (collisionFinder 1 (equalAnswers (T := Bool) false true))) := by
  have hbatch : winProb (batchCollisionGame constHash (fun _ => True)
      (collisionFinder 1 (equalAnswers (T := Bool) false true))) = 0 := by
    have hempty : ∀ ω, collisionFinder 1 (equalAnswers (T := Bool) false true)
        ω = [] := by
      intro ω
      obtain ⟨t, s⟩ := ω
      cases s
      show OracleComp.runLazy t [] (0 : ℕ)
        Cslib.Crypto.Framework.LazySampling.Table.empty
        (queryLog [] (equalAnswers false true ())) = []
      simp only [equalAnswers, queryLog]
      have h0 : (0 : ℕ) < 1 := by decide
      have hp0 : (Cslib.Crypto.Framework.LazySampling.Table.empty :
          Bool → Option Bool) false = none := rfl
      rw [OracleComp.runLazy_liftBind_of_none _ _ h0 _ hp0]
      have hp1 : Function.update
          (Cslib.Crypto.Framework.LazySampling.Table.empty :
            Bool → Option Bool) false (some (t ⟨0, h0⟩)) true = none :=
        (Function.update_of_ne (by decide : true ≠ (false : Bool)) _ _).trans rfl
      have hn1 : ¬ (0 : ℕ) + 1 < 1 := by decide
      simp only [OracleComp.runLazy, hp1, hn1, dite_false]
    rw [batchCollisionGame]
    apply winProb_map_uniform_eq_zero
    intro ω _
    obtain ⟨k, r⟩ := ω
    exact @decide_eq_false (∃ x ∈
        collisionFinder 1 (equalAnswers (T := Bool) false true) r,
        ∃ y ∈ collisionFinder 1 (equalAnswers (T := Bool) false true) r,
        x ≠ y ∧ True ∧ True ∧ constHash k x = constHash k y) ?_ (by
      rw [hempty r]
      rintro ⟨x, hx, -⟩
      simp at hx)
  intro h
  rw [prfAdvantage_prfUhf_constHash, prfAdvantage_evalKey, hbatch] at h
  norm_num at h

/-- **The polynomial hash resists every pair adversary** up to `ℓ / |F|`. -/
theorem winProb_pairCollisionGame_polyHash_le {F R : Type*} [Field F] [Fintype F] [Fintype R]
    [Nonempty R] (ℓ : ℕ) (valid : {m : List F // m.length ≤ ℓ} → Prop)
    (A : R → {m : List F // m.length ≤ ℓ} × {m : List F // m.length ≤ ℓ}) :
    winProb (pairCollisionGame (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1)
      valid A) ≤ ℓ / Fintype.card F := by
  exact IsBoundedUniversal.winProb_pairCollisionGame_le (polyHash_isBoundedUniversal ℓ)
    valid A

/-- **PRF(UHF) composition with the polynomial hash** (Boneh and Shoup, Section 7.3.2): (7.19)
with the bound `ℓ / |F|` on the pair term. -/
theorem prfAdvantage_prfUhf_polyHash_le {F KF T S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype KF] [Nonempty KF] [Fintype T] [Nonempty T] [Fintype S] [Nonempty S] (ℓ : ℕ)
    [Fintype {m : List F // m.length ≤ ℓ}] (G : KF → F → T) (Q : ℕ) [NeZero Q]
    (m₀ : {m : List F // m.length ≤ ℓ}) (D : S → OracleComp {m : List F // m.length ≤ ℓ} T Bool)
    (hD : ∀ s, FreeM.IsQueryBounded Q (D s)) :
    prfAdvantage (prfUhf (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1) G) D ≤
      prfAdvantage G
        (prfReduction (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1) D) +
        (Q : ℝ) ^ 2 / 2 * (ℓ / Fintype.card F) := by
  have h := prfAdvantage_prfUhf_le
    (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1) G Q m₀ D
    hD
  have hpair := winProb_pairCollisionGame_polyHash_le (F := F) ℓ (fun _ => True)
    (pairOfBatch Q m₀ (collisionFinder Q D))
  have h2 : (Q : ℝ) ^ 2 / 2 *
      winProb (pairCollisionGame
        (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1)
        (fun _ => True) (pairOfBatch Q m₀ (collisionFinder Q D))) ≤
      (Q : ℝ) ^ 2 / 2 * (ℓ / Fintype.card F) :=
    mul_le_mul_of_nonneg_left hpair (by positivity)
  refine h.trans ?_
  exact add_le_add_right h2 _

end Cslib.Crypto.HashThenPRF.Tests
