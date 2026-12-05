/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9162Merkle.Levels
import CSLibExt.Crypto.Hash.MerkleTree

/-!
# The RFC 9162 tree is the CSLib Merkle tree

`Cslib.Crypto.MerkleTree` hashes a list of leaves level by level, promoting an unpaired last
node, and takes the root after `⌈log₂ n⌉` levels. Its `level` is the bottom-up step `up` of
`Levels`, so its root is RFC 9162's Merkle Tree Hash of the leaf hashes (`root_eq_mth`), and the
CSLib inclusion verifier and its soundness theorem apply to RFC 9162 trees.
-/

namespace Rfc9162Merkle.Levels

open Rfc9162Merkle.Spec

variable {β : Type} (nodeH : β → β → β)

/-- `up` is `Cslib.Crypto.MerkleTree.level`. -/
theorem up_eq_level : ∀ l : List β, up nodeH l = Cslib.Crypto.MerkleTree.level nodeH l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [up, Cslib.Crypto.MerkleTree.level, up_eq_level rest]

/-- `upN j` is `j` iterations of `Cslib.Crypto.MerkleTree.level`. -/
theorem upN_eq_iterate : ∀ (j : Nat) (l : List β),
    upN nodeH j l = (Cslib.Crypto.MerkleTree.level nodeH)^[j] l
  | 0, _ => rfl
  | j + 1, l => by
    rw [upN, Function.iterate_succ_apply, up_eq_level, upN_eq_iterate j]

/-- The CSLib Merkle root of a nonempty list of leaf hashes is RFC 9162's MTH of it. -/
theorem root_eq_mth (emptyH : β) (l : List β) (hl : l ≠ []) :
    Cslib.Crypto.MerkleTree.root nodeH l = some (mth nodeH emptyH l) := by
  have h1 : 1 ≤ l.length := List.length_pos_iff.mpr hl
  unfold Cslib.Crypto.MerkleTree.root
  rw [← upN_eq_iterate, upN_eq_mth (nodeH := nodeH) emptyH l.length _ l rfl h1
    (Nat.le_pow_clog (by decide) _)]
  rfl

/-- The sibling `sib` picks is CSLib's: the neighbor at `i + 1` for even `i`, at `i - 1` for odd. -/
theorem sib_eq (i : Nat) (l : List β) :
    sib i l = (if i % 2 = 0 then l[i + 1]? else l[i - 1]?).toList := by
  unfold sib
  by_cases ho : i % 2 = 1
  · simp [ho]
  · have he : i % 2 = 0 := by omega
    by_cases hl : i + 1 < l.length
    · simp [he, hl]
    · simp [he, hl]

/-- CSLib's authentication path over `k` levels is `levelPath`, for a position inside the list. -/
theorem authPathAux_eq_levelPath : ∀ (k : Nat) (l : List β) (i : Nat), i < l.length →
    Cslib.Crypto.MerkleTree.authPathAux nodeH k l i = levelPath nodeH k i l
  | 0, _, _, _ => rfl
  | k + 1, l, i, hi => by
    rw [Cslib.Crypto.MerkleTree.authPathAux, levelPath, ← up_eq_level,
      authPathAux_eq_levelPath k (up nodeH l) (i / 2) (by rw [length_up]; omega), ← sib_eq]
    by_cases hl : l.length ≤ 1
    · rw [ite_eq_left hl, levelPath_short _ _ _ (by rw [length_up]; omega)]
      have hi0 : i = 0 := by omega
      subst hi0
      simp [sib, show ¬ (1 < l.length) by omega]
    · rw [ite_eq_right hl]

/-- **CSLib's inclusion proof is RFC 9162's.** For a leaf inside the tree, the authentication path
of `Cslib.Crypto.MerkleTree` is `PATH(m, D_n)` of §2.1.3.1, so CSLib's `verify_authPath` and
`verify_sound` apply to RFC 9162 inclusion proofs. -/
theorem authPath_eq_path (emptyH : β) (l : List β) (i : Nat) (hi : i < l.length) :
    Cslib.Crypto.MerkleTree.authPath nodeH l i = path nodeH emptyH i l := by
  unfold Cslib.Crypto.MerkleTree.authPath
  rw [authPathAux_eq_levelPath nodeH _ l i hi,
    levelPath_eq_path (nodeH := nodeH) emptyH l.length _ i l rfl hi (Nat.le_pow_clog (by decide) _)]

end Rfc9162Merkle.Levels
