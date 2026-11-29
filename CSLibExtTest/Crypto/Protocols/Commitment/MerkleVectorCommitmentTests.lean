/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Commitment.MerkleVectorCommitment
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Pairing

/-!
# Tests for Merkle vector commitments

**Wiring.** With the injective node hash `Nat.pair`, the five leaves `1, 2, 3, 4, 5` have the
root `134327` (the tree of the Merkle tree tests). Position `2` (leaf `3`) has the proof
`[4, 5, 5]`, which verifies the leaf `3` and rejects the leaf `4`; the commitment `none` is
rejected.

**Non-vacuity.** With a constant node hash on `Bool`, every two distinct inputs collide. An
adversary then wins the position-binding game at length `2` with probability `1`, and the
reduction turns it into a collision finder with advantage `1`. So the bound needs collision
resistance, and the reduction does extract collisions.

**Edge cases.** A one-leaf tree is perfectly position binding for every node hash: its commitment
is the leaf and only the empty proof verifies. The injective node hash `Nat.pair` gives advantage
`0` at every length.

**Binding without succinctness.** The identity vector commitment (the commitment is the vector
itself and proofs are empty) is correct and perfectly position binding. Its commitment determines
the vector, so over `Bool` it takes `2 ^ n` values at length `n`, with no bound independent of
`n`. A Merkle commitment with digests in a finite type `D` takes at most `|D| + 1` values at every
length.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.MerkleVectorCommitment.Tests

open Cslib.Crypto.Framework

/-- A two-stage experiment whose outcome is constant has that outcome as its distribution. -/
private theorem bind_map_const_pure {S R : Type*} (μ : PMF S) (ν : PMF R) {f : S → R → Bool}
    (b : Bool) (hf : ∀ s r, f s r = b) : (μ.bind fun s => ν.map (f s)) = PMF.pure b := by
  have : (fun s => ν.map (f s)) = fun _ => PMF.pure b :=
    funext fun s => by rw [show f s = Function.const R b from funext (hf s), PMF.map_const]
  rw [this, PMF.bind_const]

/-- The injective node hash `Nat.pair`. -/
def pairHash : ℕ × ℕ → ℕ := fun q => Nat.pair q.1 q.2

/-- The five leaves `1, 2, 3, 4, 5`. -/
def leaves : Fin 5 → ℕ := ![1, 2, 3, 4, 5]

/-- **Wiring: the commitment** to the five leaves is their Merkle root `134327`. -/
theorem commit_leaves : (scheme pairHash 5).commit leaves = some 134327 := by
  decide

/-- **Wiring: proof and verification.** Position `2` (leaf `3`) has the proof `[4, 5, 5]`. It
verifies the leaf `3` against the root `134327` and rejects the leaf `4`, and the commitment
`none` is rejected. -/
theorem prove_verify_leaves :
    (scheme pairHash 5).prove leaves 2 = [4, 5, 5] ∧
      (scheme pairHash 5).verify 2 3 (some 134327) [4, 5, 5] = true ∧
      (scheme pairHash 5).verify 2 4 (some 134327) [4, 5, 5] = false ∧
      (scheme pairHash 5).verify 2 3 none [4, 5, 5] = false := by
  decide

/-- A node hash family on `Bool` with one key and a constant hash: every two distinct inputs
collide. -/
noncomputable def constFamily : HashFamily Unit (Bool × Bool) Bool where
  gen := PMF.pure ()
  hash _ _ := false

/-- At length `2`, the adversary outputs the commitment `some false`, the position `0`, and the
leaves `false` and `true`, each with the proof `[false]`. Under the constant hash both openings
recompute the root `false`. -/
noncomputable def constAdversary :
    PositionBindingAdversary Unit 2 Bool (Option Bool) (List Bool) Unit where
  coins := PMF.pure ()
  run _ _ := (some false, 0, (false, [false]), (true, [false]))

/-- **Non-vacuity.** Against the constant node hash, `constAdversary` wins the position-binding
game with probability `1`. -/
theorem positionBindingAdvantage_constFamily :
    positionBindingAdvantage constFamily.gen (fun s => scheme (constFamily.hash s) 2)
      constAdversary = 1 := by
  rw [positionBindingAdvantage, positionBindingGame,
    bind_map_const_pure _ _ true (fun s r => ?h), winProb_pure]
  · rfl
  · obtain ⟨⟩ := s
    obtain ⟨⟩ := r
    decide

/-- **The reduction extracts a collision.** The collision finder built from `constAdversary`
has collision-finding advantage `1` against the constant node hash. -/
theorem collAdvantage_reduction_constFamily :
    collAdvantage constFamily (reduction constFamily 2 constAdversary) = 1 := by
  apply collAdvantage_eq_one_of_forall
  intro s r
  obtain ⟨⟩ := s
  obtain ⟨⟩ := r
  decide

/-- With one leaf, no output wins: only the empty proof verifies, forcing both leaves. -/
private theorem no_win_one {D : Type*} [DecidableEq D] (H : D × D → D)
    (out : Option D × Fin 1 × (D × List D) × (D × List D)) :
    ¬ PositionBindingWin (scheme H 1) out := by
  intro hwin
  obtain ⟨c, i, ⟨x, p⟩, ⟨x', p'⟩⟩ := out
  obtain ⟨h1, h2, hne⟩ := hwin
  cases c with
  | none => simp [scheme] at h1
  | some r =>
    have h1' : MerkleTree.verify (Function.curry H) 1 (i : ℕ) x p r = true := h1
    have h2' : MerkleTree.verify (Function.curry H) 1 (i : ℕ) x' p' r = true := h2
    rw [MerkleTree.verify_eq_true_iff] at h1' h2'
    obtain ⟨-, hrec⟩ := h1'
    obtain ⟨-, hrec'⟩ := h2'
    rw [show Nat.clog 2 1 = 0 from by decide] at hrec hrec'
    rcases p with _ | ⟨_, _⟩
    · rcases p' with _ | ⟨_, _⟩
      · simp only [MerkleTree.recompute, Option.some.injEq] at hrec hrec'
        exact (hne (hrec.trans hrec'.symm)).elim
      · simp [MerkleTree.recompute] at hrec'
    · simp [MerkleTree.recompute] at hrec

/-- **One leaf.** For every node hash family, a one-leaf tree is perfectly position binding: its
commitment is the leaf, and only the empty proof verifies. -/
theorem positionBindingAdvantage_one_leaf {K D R : Type*} [DecidableEq D]
    (F : HashFamily K (D × D) D) (A : PositionBindingAdversary K 1 D (Option D) (List D) R) :
    positionBindingAdvantage F.gen (fun s => scheme (F.hash s) 1) A = 0 := by
  rw [positionBindingAdvantage, positionBindingGame,
    bind_map_const_pure _ _ false (fun k r => ?h), winProb_pure]
  · rfl
  · exact decide_eq_false (no_win_one (F.hash k) (A.run k r))

/-- For an injective node hash, two leaf-to-root recomputations reaching one root start from
one leaf. This is the lockstep argument of the private `findCollisionAux_complete`. -/
private theorem recompute_eq_of_injective {A : Type*} (h : A → A → A)
    (hinj : Function.Injective (Function.uncurry h)) :
    ∀ (k n i : ℕ) (x : A) (p : List A) (y : A) (q : List A) (r : A),
      MerkleTree.recompute h k n i x p = some r →
      MerkleTree.recompute h k n i y q = some r → x = y
  | 0, _, _, _, p, _, q, _, hx, hy => by
    rcases p with _ | ⟨_, _⟩
    · rcases q with _ | ⟨_, _⟩
      · simp only [MerkleTree.recompute, Option.some.injEq] at hx hy
        exact hx.trans hy.symm
      · simp [MerkleTree.recompute] at hy
    · simp [MerkleTree.recompute] at hx
  | k + 1, n, i, x, p, y, q, _, hx, hy => by
    simp only [MerkleTree.recompute] at hx hy
    by_cases hodd : i % 2 = 1
    · simp only [hodd, ↓reduceIte] at hx hy
      rcases p with _ | ⟨sx, px⟩
      · simp at hx
      rcases q with _ | ⟨sy, py⟩
      · simp at hy
      have heq := recompute_eq_of_injective h hinj k _ _ _ _ _ _ _ hx hy
      have heq' : Function.uncurry h (sx, x) = Function.uncurry h (sy, y) := heq
      exact congrArg Prod.snd (hinj heq')
    · simp only [hodd, ↓reduceIte] at hx hy
      by_cases hnext : i + 1 < n
      · simp only [hnext, ↓reduceIte] at hx hy
        rcases p with _ | ⟨sx, px⟩
        · simp at hx
        rcases q with _ | ⟨sy, py⟩
        · simp at hy
        have heq := recompute_eq_of_injective h hinj k _ _ _ _ _ _ _ hx hy
        have heq' : Function.uncurry h (x, sx) = Function.uncurry h (y, sy) := heq
        exact congrArg Prod.fst (hinj heq')
      · simp only [hnext, ↓reduceIte] at hx hy
        exact recompute_eq_of_injective h hinj k _ _ _ _ _ _ _ hx hy

/-- The uncurried node hash built from `Nat.pair` is injective. -/
private theorem pairHash_injective :
    Function.Injective (Function.uncurry (Function.curry pairHash)) := by
  intro a b hab
  have hab' : Nat.pair a.1 a.2 = Nat.pair b.1 b.2 := hab
  have h := congrArg Nat.unpair hab'
  rw [Nat.unpair_pair, Nat.unpair_pair] at h
  exact h

/-- Against `pairHash`, no output wins: two verifying openings start from one leaf. -/
private theorem no_win_pairHash (n : ℕ)
    (out : Option ℕ × Fin n × (ℕ × List ℕ) × (ℕ × List ℕ)) :
    ¬ PositionBindingWin (scheme pairHash n) out := by
  intro hwin
  obtain ⟨c, i, ⟨x, p⟩, ⟨x', p'⟩⟩ := out
  obtain ⟨h1, h2, hne⟩ := hwin
  cases c with
  | none => simp [scheme] at h1
  | some r =>
    have h1' : MerkleTree.verify (Function.curry pairHash) n (i : ℕ) x p r = true := h1
    have h2' : MerkleTree.verify (Function.curry pairHash) n (i : ℕ) x' p' r = true := h2
    rw [MerkleTree.verify_eq_true_iff] at h1' h2'
    obtain ⟨-, hrec⟩ := h1'
    obtain ⟨-, hrec'⟩ := h2'
    have heq : x = x' :=
      recompute_eq_of_injective _ pairHash_injective _ _ _ _ _ _ _ _ hrec hrec'
    exact hne heq

/-- **An injective node hash.** With `Nat.pair` as the node hash, every position-binding
adversary has advantage `0`, at every length. -/
theorem positionBindingAdvantage_pairHash {R : Type*} (n : ℕ)
    (A : PositionBindingAdversary Unit n ℕ (Option ℕ) (List ℕ) R) :
    positionBindingAdvantage (PMF.pure ()) (fun _ => scheme pairHash n) A = 0 := by
  rw [positionBindingAdvantage, positionBindingGame,
    bind_map_const_pure _ _ false (fun k r => ?h), winProb_pure]
  · rfl
  · exact decide_eq_false (no_win_pairHash n (A.run k r))

/-- The **identity vector commitment** ("send the vector"): the commitment is the vector itself,
proofs are empty, and the verifier reads the claimed position off the commitment. -/
def identity (n : ℕ) (X : Type*) [DecidableEq X] :
    VectorCommitmentScheme n X (Fin n → X) Unit where
  commit T := T
  prove _ _ := ()
  verify i x c _ := decide (c i = x)

/-- The identity vector commitment is correct. -/
theorem identity_correct (n : ℕ) (X : Type*) [DecidableEq X] : (identity n X).Correct := by
  intro T i
  simp [identity]

/-- Against the identity scheme, no output wins: both openings read one vector entry. -/
private theorem no_win_identity (n : ℕ) (X : Type*) [DecidableEq X]
    (out : (Fin n → X) × Fin n × (X × Unit) × (X × Unit)) :
    ¬ PositionBindingWin (identity n X) out := by
  intro hwin
  obtain ⟨c, i, ⟨x, _⟩, ⟨x', _⟩⟩ := out
  obtain ⟨h1, h2, hne⟩ := hwin
  have h1' : decide (c i = x) = true := h1
  have h2' : decide (c i = x') = true := h2
  have e1 := of_decide_eq_true h1'
  have e2 := of_decide_eq_true h2'
  exact hne (e1.symm.trans e2)

/-- **Binding.** The identity vector commitment is perfectly position binding: every adversary
has advantage `0`, for every key distribution. -/
theorem positionBindingAdvantage_identity {K R : Type*} (n : ℕ) (X : Type*) [DecidableEq X]
    (gen : PMF K) (A : PositionBindingAdversary K n X (Fin n → X) Unit R) :
    positionBindingAdvantage gen (fun _ => identity n X) A = 0 := by
  rw [positionBindingAdvantage, positionBindingGame,
    bind_map_const_pure _ _ false (fun k r => ?h), winProb_pure]
  · rfl
  · exact decide_eq_false (no_win_identity n X (A.run k r))

/-- **Not succinct.** Over `Bool` the identity vector commitment takes `2 ^ n` values at length
`n`, so no bound on its number of commitments holds at every length. -/
theorem identity_commitments_unbounded :
    ¬ ∃ B : ℕ, ∀ n, Nat.card (Set.range (identity n Bool).commit) ≤ B := by
  rintro ⟨B, hB⟩
  have hrange : Set.range (identity B Bool).commit = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hcard : Nat.card (Set.range (identity B Bool).commit) = 2 ^ B := by
    rw [hrange, Nat.card_univ, Nat.card_eq_fintype_card]
    simp [Fintype.card_pi]
  have hle := hB B
  rw [hcard] at hle
  have hlt : B < 2 ^ B := Nat.lt_two_pow_self
  omega

/-- **Merkle commitments have constant size.** With digests in a finite type `D`, the Merkle
vector commitment takes at most `|D| + 1` values at every length (a digest or `none`). -/
theorem merkle_commitments_le {D : Type*} [DecidableEq D] [Fintype D] (H : D × D → D) (n : ℕ) :
    Nat.card (Set.range (scheme H n).commit) ≤ Fintype.card D + 1 := by
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card ↥(Set.range (scheme H n).commit)
      ≤ Fintype.card (Option D) := Fintype.card_subtype_le _
    _ = Fintype.card D + 1 := Fintype.card_option

end Cslib.Crypto.Protocols.Commitment.MerkleVectorCommitment.Tests
