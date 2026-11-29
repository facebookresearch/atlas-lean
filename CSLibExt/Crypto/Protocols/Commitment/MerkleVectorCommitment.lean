/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Hash.MerkleTree.Collision
public import CSLibExt.Crypto.Protocols.Commitment.VectorCommitment

/-!
# Merkle trees as position-binding vector commitments

For a two-to-one node hash `H : D × D → D` and a length `n`, `scheme H n` packages the Merkle trees
of `CSLibExt.Crypto.Hash.MerkleTree` as a vector commitment scheme
(`Cslib.Crypto.Protocols.Commitment.VectorCommitmentScheme`): the commitment to `T : Fin n → D` is
the Merkle root of the leaves `T 0, …, T (n - 1)` (it is `none` only for `n = 0`), the proof for
position `i` is the authentication path of leaf `i`, and verification runs the Merkle verifier for
`n` leaves. As in `MerkleTree`, leaves are elements of `D` that enter the tree unhashed, and an
unpaired node is promoted. The root alone does not determine the number of leaves; the scheme
fixes it, as in Boneh and Shoup's Definition 8.3, where the scheme is defined over `Xⁿ`.

* `scheme_correct`: honest authentication paths verify (`MerkleTree.verify_authPath`).
* `extract`, `collision_of_openings` (**collision extraction**): if two openings verify distinct
  entries at one position against one commitment, then `MerkleTree.findCollisionAux`, which walks
  the two claimed leaf-to-root paths in lockstep, returns two distinct inputs of `H` with the
  same output.
* `reduction`, `positionBindingAdvantage_le` (**position binding from collision resistance**,
  Boneh and Shoup, Theorem 8.8): for a keyed hash family `F` whose key is the only public
  parameter, the position-binding advantage of every adversary against the family
  `fun s => scheme (F.hash s) n` is at most the collision-finding advantage
  `Framework.collAdvantage F (reduction F n A)` (the experiment `Hash-coll` of Katz and Lindell,
  Definition 5.2). The reduction runs the adversary on the same key and the same coins and
  applies `extract` to its output.
* `positionBindingAdvantage_eq_zero_of_injective`: with an injective node hash no adversary wins.

The bound is concrete. Theorem 8.8 states its asymptotic reading: Merkle trees are a secure
authenticated data structure scheme if the node hash is collision resistant.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 8.9 (Merkle trees) and Section 8.9.1, Definition 8.3, Attack Game 8.2 and Theorem 8.8.
* J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 2nd ed., CRC Press, 2014,
  Definition 5.2.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.MerkleVectorCommitment

open Cslib.Crypto.Framework

private theorem length_iterate_level_pos {A : Type*} (h : A → A → A) (k : ℕ)
    (l : List A) (hl : 0 < l.length) :
    0 < ((MerkleTree.level h)^[k] l).length := by
  induction k generalizing l with
  | zero => simpa using hl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [MerkleTree.length_level]
    omega

private theorem root_ne_none {A : Type*} (h : A → A → A) (l : List A)
    (hl : 0 < l.length) : MerkleTree.root h l ≠ none := by
  unfold MerkleTree.root
  have hpos := length_iterate_level_pos h (Nat.clog 2 l.length) l hl
  cases hL : ((MerkleTree.level h)^[Nat.clog 2 l.length] l) with
  | nil =>
    rw [hL] at hpos
    simp at hpos
  | cons hd tl =>
    simp

private theorem findCollisionAux_complete {A : Type*} [DecidableEq A]
    (h : A → A → A) :
    ∀ (k n i : ℕ) (x : A) (p : List A) (y : A) (q : List A) (r : A),
      x ≠ y → MerkleTree.recompute h k n i x p = some r →
        MerkleTree.recompute h k n i y q = some r →
        ∃ c, MerkleTree.findCollisionAux h k n i x p y q = some c ∧
          IsCollision (Function.uncurry h) c
  | 0, _, _, x, p, y, q, _, hxy, hx, hy => by
      rcases p with _ | ⟨_, _⟩
      · rcases q with _ | ⟨_, _⟩
        · simp only [MerkleTree.recompute, Option.some.injEq] at hx hy
          exact (hxy (hx.trans hy.symm)).elim
        · simp [MerkleTree.recompute] at hy
      · simp [MerkleTree.recompute] at hx
  | k + 1, n, i, x, p, y, q, r, hxy, hx, hy => by
      simp only [MerkleTree.recompute] at hx hy
      by_cases hodd : i % 2 = 1
      · simp only [hodd, ↓reduceIte] at hx hy
        rcases p with _ | ⟨sx, px⟩
        · simp at hx
        rcases q with _ | ⟨sy, py⟩
        · simp at hy
        have hpair : (sx, x) ≠ (sy, y) := fun heq => hxy (Prod.mk.inj heq).2
        by_cases hout : h sx x = h sy y
        · refine ⟨((sx, x), (sy, y)), ?_, hpair, hout⟩
          simp [MerkleTree.findCollisionAux, hodd, hpair, hout]
        · obtain ⟨c, hc, hcoll⟩ :=
            findCollisionAux_complete h k ((n + 1) / 2) (i / 2) (h sx x) px
              (h sy y) py r hout hx hy
          refine ⟨c, ?_, hcoll⟩
          simp [MerkleTree.findCollisionAux, hodd, hpair, hout, hc]
      · simp only [hodd, ↓reduceIte] at hx hy
        by_cases hnext : i + 1 < n
        · simp only [hnext, ↓reduceIte] at hx hy
          rcases p with _ | ⟨sx, px⟩
          · simp at hx
          rcases q with _ | ⟨sy, py⟩
          · simp at hy
          have hpair : (x, sx) ≠ (y, sy) := fun heq => hxy (Prod.mk.inj heq).1
          by_cases hout : h x sx = h y sy
          · refine ⟨((x, sx), (y, sy)), ?_, hpair, hout⟩
            simp [MerkleTree.findCollisionAux, hodd, hnext, hpair, hout]
          · obtain ⟨c, hc, hcoll⟩ :=
              findCollisionAux_complete h k ((n + 1) / 2) (i / 2) (h x sx) px
                (h y sy) py r hout hx hy
            refine ⟨c, ?_, hcoll⟩
            simp [MerkleTree.findCollisionAux, hodd, hnext, hpair, hout, hc]
        · simp only [hnext, ↓reduceIte] at hx hy
          obtain ⟨c, hc, hcoll⟩ :=
            findCollisionAux_complete h k ((n + 1) / 2) (i / 2) x p y q r hxy
              hx hy
          exact ⟨c, by simp [MerkleTree.findCollisionAux, hodd, hnext, hc], hcoll⟩

/-- The **Merkle vector commitment** with node hash `H` for vectors of `n` leaves: commit to the
Merkle root of `T 0, …, T (n - 1)`, prove position `i` with the authentication path of leaf `i`,
and verify a claimed leaf with the Merkle verifier for `n` leaves, rejecting the commitment
`none`. -/
def scheme {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ) :
    VectorCommitmentScheme n D (Option D) (List D) where
  commit T := MerkleTree.root (Function.curry H) (List.ofFn T)
  prove T i := MerkleTree.authPath (Function.curry H) (List.ofFn T) (i : ℕ)
  verify i x c p := match c with
    | some r => MerkleTree.verify (Function.curry H) n (i : ℕ) x p r
    | none => false

/-- **Correctness** of the Merkle vector commitment: the authentication path of every leaf
verifies against the root. -/
theorem scheme_correct {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ) :
    (scheme H n).Correct := by
  intro T i
  have hlen : (List.ofFn T).length = n := List.length_ofFn
  have hi : (i : ℕ) < n := i.isLt
  have hlpos : 0 < (List.ofFn T).length := by omega
  have hx : (List.ofFn T)[(i : ℕ)]? = some (T i) := by
    rw [List.getElem?_ofFn]
    simp [hi]
  cases hr : MerkleTree.root (Function.curry H) (List.ofFn T) with
  | none =>
    exact absurd hr (root_ne_none _ _ hlpos)
  | some r =>
    have hverify :=
      MerkleTree.verify_authPath (h := Function.curry H) hx hr
    rw [hlen] at hverify
    simp only [scheme, hr] at hverify ⊢
    exact hverify

/-- The collision candidate extracted from an adversary output `(c, i, (x, π), (x', π'))`: the
first pair of distinct inputs of `H` with equal outputs met when walking the paths of `x` and `x'`
from position `i` in lockstep (`MerkleTree.findCollisionAux`), or the non-collision
`((x, x), (x, x))` if the walk meets none. The commitment `c` is not used. -/
def extract {D : Type*} [DecidableEq D] (H : D × D → D) (n : ℕ)
    (out : Option D × Fin n × (D × List D) × (D × List D)) : (D × D) × (D × D) :=
  (MerkleTree.findCollisionAux (Function.curry H) (Nat.clog 2 n) n (out.2.1 : ℕ) out.2.2.1.1
      out.2.2.1.2 out.2.2.2.1 out.2.2.2.2).getD
    ((out.2.2.1.1, out.2.2.1.1), (out.2.2.1.1, out.2.2.1.1))

/-- **Collision extraction** (the argument behind Boneh and Shoup, Theorem 8.8): if two openings
at position `i` verify distinct leaves `x ≠ x'` against one commitment `c`, then `extract` returns
a collision of `H`: two distinct inputs with the same output. -/
theorem collision_of_openings {D : Type*} [DecidableEq D] {H : D × D → D} {n : ℕ}
    {c : Option D} {i : Fin n} {x x' : D} {p p' : List D} (hne : x ≠ x')
    (h₁ : (scheme H n).verify i x c p = true) (h₂ : (scheme H n).verify i x' c p' = true) :
    IsCollision H (extract H n (c, i, (x, p), (x', p'))) := by
  simp only [scheme] at h₁ h₂
  cases c with
  | none =>
    simp at h₁
  | some r =>
    simp only at h₁ h₂
    rw [MerkleTree.verify_eq_true_iff] at h₁ h₂
    obtain ⟨_, hrec₁⟩ := h₁
    obtain ⟨_, hrec₂⟩ := h₂
    obtain ⟨c', hc', hcoll⟩ :=
      findCollisionAux_complete (Function.curry H) _ _ _ _ _ _ _ _ hne hrec₁
        hrec₂
    have hext : extract H n (some r, i, (x, p), (x', p')) = c' := by
      simp [extract, hc']
    rw [hext]
    exact hcoll

/-- The collision finder built from a position-binding adversary against Merkle vector
commitments: on the same key and the same coins, run the adversary and extract a collision of the
node hash from its two openings. -/
def reduction {K D R : Type*} [DecidableEq D] (F : HashFamily K (D × D) D) (n : ℕ)
    (A : PositionBindingAdversary K n D (Option D) (List D) R) : CollisionFinder K (D × D) R where
  coins := A.coins
  find s r := extract (F.hash s) n (A.run s r)

private theorem win_implies_collision {D : Type*} [DecidableEq D] (H : D × D → D)
    (n : ℕ) (out : Option D × Fin n × (D × List D) × (D × List D))
    (hwin : PositionBindingWin (scheme H n) out) :
    IsCollision H (extract H n out) := by
  obtain ⟨c, i, ⟨x, p⟩, ⟨x', p'⟩⟩ := out
  simp only [PositionBindingWin] at hwin
  obtain ⟨h₁, h₂, hne⟩ := hwin
  exact collision_of_openings hne h₁ h₂

/-- **Position binding of Merkle trees from collision resistance** (Boneh and Shoup,
Theorem 8.8): for every keyed node hash family `F` (an arbitrary key distribution `F.gen`) and
every position-binding adversary `A` (with arbitrary coins), the success probability in the
position-binding experiment for the Merkle vector commitments `scheme (F.hash s) n` under a key
`s ← F.gen` is at most the collision-finding advantage of `reduction F n A` against `F`. -/
theorem positionBindingAdvantage_le {K D R : Type*} [DecidableEq D]
    (F : HashFamily K (D × D) D) (n : ℕ)
    (A : PositionBindingAdversary K n D (Option D) (List D) R) :
    positionBindingAdvantage F.gen (fun s => scheme (F.hash s) n) A ≤
      collAdvantage F (reduction F n A) := by
  simp only [positionBindingAdvantage, collAdvantage, positionBindingGame, collGame,
    reduction]
  apply winProb_bind_map_mono
  intro s _ r hf
  have hwin := of_decide_eq_true hf
  have hcoll := win_implies_collision (F.hash s) n (A.run s r) hwin
  exact decide_eq_true hcoll

/-- **Perfect position binding for an injective node hash**: if `F.hash s` is injective for every
key `s`, every position-binding adversary has advantage `0`. -/
theorem positionBindingAdvantage_eq_zero_of_injective {K D R : Type*} [DecidableEq D]
    (F : HashFamily K (D × D) D) (hinj : ∀ s, Function.Injective (F.hash s)) (n : ℕ)
    (A : PositionBindingAdversary K n D (Option D) (List D) R) :
    positionBindingAdvantage F.gen (fun s => scheme (F.hash s) n) A = 0 := by
  have hle := positionBindingAdvantage_le F n A
  rw [collAdvantage_eq_zero_of_injective F hinj (reduction F n A)] at hle
  have hnonneg :
      0 ≤ positionBindingAdvantage F.gen (fun s => scheme (F.hash s) n) A :=
    winProb_nonneg _
  exact le_antisymm hle hnonneg

end Cslib.Crypto.Protocols.Commitment.MerkleVectorCommitment
