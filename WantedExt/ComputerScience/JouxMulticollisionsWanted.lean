/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Hash.MerkleDamgard

/-!
# Joux multicollisions for an iterated hash function

The Merkle–Damgård hash with length strengthening built from a compression function
`h : S × B → S`, an initial value `iv` and a length encoding is
`Cslib.Crypto.MerkleDamgard.hash`. Joux's observation is that `t` successive single-block
collisions of the compression function, each starting from the chaining value the previous ones
reach, give `2 ^ t` messages of `t` blocks with the same hash: choosing either block of the
`i`-th colliding pair leaves the chaining value, and hence the final hash, unchanged, and the
`2 ^ t` choices give pairwise distinct messages.

Each single-block collision is a collision of the one-block function `fun x => h (c, x)` from
the current chaining value `c`. When `S` and `B` are finite and nonempty and `|B| ≥ 100 * |S|`,
`Cslib.Crypto.BirthdayCollisionFinder.birthdayCollisionFinder` finds one with probability at
least `1 / 2` from `⌈2 * √|S|⌉ + 1` uniform samples, each costing one evaluation of that
function. Repeating a failed search, the `t` collisions therefore take `O(t * √|S|)` evaluations
of the compression function in expectation. That count is derived here from the one-search
bound; no declaration states it, and without the hypothesis `|B| ≥ 100 * |S|` there need be no
collision to find, as when `|B| ≤ |S|` and `h (c, ·)` is injective.
-/

@[expose] public section

namespace WantedExt.ComputerScience.JouxMulticollisionsWanted

open Cslib.Crypto.MerkleDamgard

/-- **Joux multicollisions for an iterated hash function** (Joux 2004). Let `h : S × B → S` be a
compression function, `iv : S` an initial value and `lenBlock : ℕ → B` a length encoding, and
let `hash` be the Merkle–Damgård hash with length strengthening they define, so that the hash of
a list of blocks `(x₁, …, x_L)` is `h (z_L, lenBlock L)` with `z₀ = iv` and `zᵢ = h (zᵢ₋₁, xᵢ)`.

Let `t` be a natural number, let `b, b' : Fin t → B` be two families of blocks and let
`c : Fin (t + 1) → S` be chaining values with `c 0 = iv` and `c (i + 1) = h (c i, b i)` for every
`i`, and suppose that for every `i` the blocks `b i` and `b' i` are distinct and collide from
`c i`, that is, `h (c i, b' i) = h (c i, b i)`.

For a choice `ε : Fin t → Bool` write `m ε` for the message of `t` blocks whose `i`-th block is
`b' i` when `ε i` holds and `b i` otherwise. Then the `2 ^ t` messages `m ε` are pairwise
distinct, and every one of them has the same hash as `m` taken with all choices false, the
message `(b 0, …, b (t-1))`.

Source: A. Joux, "Multicollisions in Iterated Hash Functions. Application to Cascaded
Constructions", Advances in Cryptology (CRYPTO 2004), Lecture Notes in Computer Science 3152,
Springer, 2004; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version
0.6, 2023, Section 8.4.1 ("Joux's attack"). The sources' further claims are not stated
here: that the `t` collisions are found
by birthday searches costing `O(t * 2 ^ (n / 2))` compression evaluations for `n`-bit chaining
values, and that a collision of the concatenation of two such hashes then costs
`O(n * 2 ^ (n / 2))` evaluations. For the first, the cost of one search is
`Cslib.Crypto.BirthdayCollisionFinder.birthdayCollisionFinder` applied to the one-block
function `fun x => h (c i, x)`, under that theorem's own hypotheses on `S` and `B`. -/
theorem_wanted multicollision_of_blockCollisions {S B : Type*} [DecidableEq B]
    (h : S × B → S) (iv : S) (lenBlock : ℕ → B) {t : ℕ} (b b' : Fin t → B)
    (c : Fin (t + 1) → S) (hc0 : c 0 = iv)
    (hchain : ∀ i : Fin t, c i.succ = h (c i.castSucc, b i))
    (hne : ∀ i : Fin t, b i ≠ b' i)
    (hcoll : ∀ i : Fin t, h (c i.castSucc, b' i) = h (c i.castSucc, b i)) :
    (Function.Injective fun ε : Fin t → Bool => List.ofFn fun i => if ε i then b' i else b i) ∧
      (Finset.univ.image fun ε : Fin t → Bool =>
          List.ofFn fun i => if ε i then b' i else b i).card = 2 ^ t ∧
      ∀ ε : Fin t → Bool,
        hash h iv lenBlock (List.ofFn fun i => if ε i then b' i else b i)
          = hash h iv lenBlock (List.ofFn b)

end WantedExt.ComputerScience.JouxMulticollisionsWanted
