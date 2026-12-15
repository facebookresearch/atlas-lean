/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.ReplicatedSharing

/-!
# Examples of replicated three-party secret sharing

Modulo `8`: the pairs of a sharing of `6`; a linear combination with public coefficients; the
local products of two sharings and their resharing with a triple that sums to `0`; and a zero
sharing from a toy keyed function. Modulo `2`, the sharing of `1` gives each of the four triples
that sum to `1` probability `1 / 4` and the other triples probability `0`. Modulo `2 ^ k`, the
statements of the module specialize to the ring of the sources.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.ReplicatedSharing

open Cslib.Probability.PMF (uniformOfFintype)

-- The shares `1`, `2`, `3` of `6` modulo `8`: party `2` holds `(x₂, x₀)`, so any two parties see
-- every share.
private theorem pairs_example :
    (∑ j, (![1, 2, 3] : Fin 3 → ZMod 8) j) = 6 ∧ pair (![1, 2, 3] : Fin 3 → ZMod 8) 0 = (1, 2) ∧
      pair (![1, 2, 3] : Fin 3 → ZMod 8) 1 = (2, 3) ∧
      pair (![1, 2, 3] : Fin 3 → ZMod 8) 2 = (3, 1) := by
  decide

-- `2x + 3y + 5` for the sharings `(1, 2, 3)` of `6` and `(4, 5, 6)` of `15`: the constant is
-- added to share `0` only, and the shares sum to `2 * 6 + 3 * 15 + 5 = 62 = 6` modulo `8`.
private theorem linComb_example :
    linComb (2 : ZMod 8) 3 5 ![1, 2, 3] ![4, 5, 6] = ![3, 3, 0] ∧
      ∑ j, linComb (2 : ZMod 8) 3 5 ![1, 2, 3] ![4, 5, 6] j = 2 * 6 + 3 * 15 + 5 := by
  decide

-- The local products of the same sharings are `(17, 37, 36) = (1, 5, 4)` modulo `8`; they sum to
-- `6 * 15 = 90 = 2`, and so do the reshared values for the zero sharing `(1, 2, 5)`.
private theorem localProducts_example :
    localProducts (![1, 2, 3] : Fin 3 → ZMod 8) ![4, 5, 6] = ![1, 5, 4] ∧
      ∑ i, localProducts (![1, 2, 3] : Fin 3 → ZMod 8) ![4, 5, 6] i = 6 * 15 ∧
      reshare (![1, 2, 3] : Fin 3 → ZMod 8) ![4, 5, 6] ![1, 2, 5] = ![2, 7, 1] ∧
      ∑ i, reshare (![1, 2, 3] : Fin 3 → ZMod 8) ![4, 5, 6] ![1, 2, 5] i = 6 * 15 := by
  decide

-- A toy keyed function with keys in `Fin 4` and counter values in `ℕ`: at the counter value `5`,
-- with the keys `(1, 2, 3)`, the zero sharing is `(F 1 5 - F 3 5, F 2 5 - F 1 5, F 3 5 - F 2 5)`,
-- that is `(6 - 24, 14 - 6, 24 - 14) = (6, 0, 2)` modulo `8`.
private def toyKeyed (k : Fin 4) (j : ℕ) : ZMod 8 :=
  k.val * j + k.val ^ 2

private theorem prfZeroSharing_example :
    prfZeroSharing toyKeyed ![1, 2, 3] 5 = ![6, 0, 2] ∧
      ∑ i, prfZeroSharing toyKeyed ![1, 2, 3] 5 i = 0 := by
  decide

-- The setup key view of party `0` is `(k₀, k₂)`. One step returns the keyed zero sharing at the
-- current counter, preserves every key, and advances the counter with the supplied successor.
private theorem prfZeroSharingState_example :
    let state : PRFZeroSharingState (Fin 4) ℕ := ⟨![1, 2, 3], 5⟩
    state.keyView 0 = (1, 3) ∧
      (prfZeroSharingStep toyKeyed Nat.succ state).1 = ![6, 0, 2] ∧
      (prfZeroSharingStep toyKeyed Nat.succ state).2.keys = state.keys ∧
      (prfZeroSharingStep toyKeyed Nat.succ state).2.counter = 6 := by
  decide

-- Modulo `2`, four of the eight triples sum to `1`, and the sharing of `1` is uniform on them.
private theorem shareDist_mod_two :
    shareDist (1 : ZMod 2) ![1, 0, 0] = 4⁻¹ ∧ shareDist (1 : ZMod 2) ![1, 1, 1] = 4⁻¹ ∧
      shareDist (1 : ZMod 2) ![1, 1, 0] = 0 := by
  have hcard : ({s | ∑ i, s i = 1} : Finset (Fin 3 → ZMod 2)).card = 4 := by decide
  have h₁ : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ ({s | ∑ i, s i = 1} : Finset (Fin 3 → ZMod 2)) := by
    decide
  have h₂ : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ ({s | ∑ i, s i = 1} : Finset (Fin 3 → ZMod 2)) := by
    decide
  have h₃ : (![1, 1, 0] : Fin 3 → ZMod 2) ∉ ({s | ∑ i, s i = 1} : Finset (Fin 3 → ZMod 2)) := by
    decide
  rw [shareDist]
  simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hcard, h₁, h₂, h₃, ↓reduceIte,
    Nat.cast_ofNat, and_self]

-- The statements of the module modulo `2 ^ k`, the ring of the sources.
example (k : ℕ) (x : ZMod (2 ^ k)) (i : Fin 3) :
    (shareDist x).map (fun s => pair s i) = uniformOfFintype (ZMod (2 ^ k) × ZMod (2 ^ k)) :=
  (shareDist_spec x).2 i

example (k : ℕ) (x y : Fin 3 → ZMod (2 ^ k)) :
    (shareDist (0 : ZMod (2 ^ k))).map (reshare x y) = shareDist ((∑ j, x j) * ∑ j, y j) :=
  (reshare_spec x y).2.2.2.2

example (k : ℕ) (F : Fin 4 → ℕ → ZMod (2 ^ k)) (keys : Fin 3 → Fin 4) (j : ℕ) :
    ∑ i, prfZeroSharing F keys j i = 0 :=
  (prfZeroSharing_spec F).1 keys j

end Cslib.Crypto.PPML.ReplicatedSharing
