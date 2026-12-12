/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.AdmissiblePairing
import CSLibExt.Crypto.PublicKey.TripartiteDiffieHellman
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for tripartite Diffie–Hellman

The pairing `(x, y) ↦ x y` on `ℤ/5ℤ`, written multiplicatively as `Multiplicative (ZMod 5)`, is
bilinear and non-degenerate. With secrets `a = 2`, `b = 3`, `c = 4` and `P = Q = g`, where `g` is
the residue `1` (`Multiplicative.ofAdd 1`), the three parties all obtain the residue `24 = 4`, and
`e(g, g)` generates the target. The trivial pairing gives the constant key, the identity, which is
why non-degeneracy matters.
-/

namespace CSLibExtTest.Crypto.PublicKey.TripartiteDiffieHellman

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.TripartiteDiffieHellman

private abbrev G := Multiplicative (ZMod 5)

private abbrev g : G := Multiplicative.ofAdd 1

/-- Multiplication in `ℤ/5ℤ`, as a pairing of the multiplicative copies. -/
private def pairing : G →* G →* G :=
  MonoidHom.mk'
    (fun x => MonoidHom.mk' (fun y => Multiplicative.ofAdd (x.toAdd * y.toAdd))
      (fun y y' => by simp [toAdd_mul, mul_add, ofAdd_add]))
    (fun x x' => by ext y; simp [toAdd_mul, add_mul, ofAdd_add])

private theorem pairing_apply (x y : G) :
    pairing x y = Multiplicative.ofAdd (x.toAdd * y.toAdd) := rfl

private theorem generating : Subgroup.zpowers g = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.mpr fun X => Subgroup.mem_zpowers_iff.mpr ⟨X.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, show (g.toAdd : ZMod 5) = 1 from rfl, zsmul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem card_G : Nat.card G = 5 := by simp [G]

/-- The broadcast `(g ^ a, g ^ a)` of a party with secret `a`. -/
private abbrev B (a : ZMod 5) : G × G := broadcast g g a

-- All three parties agree on `e(g, g) ^ (2 * 3 * 4)`, which is the residue `4`.
example : partyKey pairing (2 : ZMod 5) (B 3) (B 4) = Multiplicative.ofAdd 4 ∧
    partyKey pairing (3 : ZMod 5) (B 2) (B 4) = Multiplicative.ofAdd 4 ∧
    partyKey pairing (4 : ZMod 5) (B 2) (B 3) = Multiplicative.ofAdd 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := keys_eq pairing g g (2 : ZMod 5) 3 4
  rw [h₁, h₂, h₃]
  decide

-- Distinct points: with `P = g` and `Q = g ^ 2` the key is `e(g, g ^ 2) ^ 24`, the residue `3`.
example : partyKey pairing (2 : ZMod 5) (broadcast g (g ^ 2) (3 : ZMod 5))
    (broadcast g (g ^ 2) (4 : ZMod 5)) = Multiplicative.ofAdd 3 := by
  rw [(keys_eq pairing g (g ^ 2) (2 : ZMod 5) 3 4).1]
  decide

-- The same key with the exponent product taken modulo `5`.
example : partyKey pairing (2 : ZMod 5) (B 3) (B 4) = gpow (pairing g g) (4 : ZMod 5) := by
  rw [(keys_eq_of_card card_G pairing g g 2 3 4).1]
  decide

-- A party pairs the first point of the first broadcast with the second point of the second.
example : partyKey pairing (1 : ZMod 5) (g, 1) (1, g) = Multiplicative.ofAdd 1 := by
  decide

-- `e(g, g)` generates the target group.
example : Subgroup.zpowers (pairing g g) = ⊤ :=
  Cslib.Crypto.Framework.zpowers_pairing_eq_top Nat.prime_five card_G pairing ⟨g, g, by decide⟩
    generating generating

-- The trivial pairing gives the identity as the key.
example (a b c : ZMod 5) : partyKey (1 : G →* G →* G) a (B b) (B c) = 1 := by
  simp [partyKey, gpow]

-- A run with three different secrets is a possible outcome: the secrets are drawn separately.
example : (⟨B 1, B 2, B 3, partyKey pairing (1 : ZMod 5) (B 2) (B 3),
    partyKey pairing (2 : ZMod 5) (B 1) (B 3), partyKey pairing (3 : ZMod 5) (B 1) (B 2)⟩ :
    Transcript G G G) ∈ (protocol 5 g g pairing).support := by
  simp only [protocol, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
  exact ⟨1, by simp, 2, by simp, 3, by simp, rfl⟩

-- Every run of the protocol gives the three parties the same key.
example (t : Transcript G G G) (ht : t ∈ (protocol 5 g g pairing).support) :
    t.keyA = t.keyB ∧ t.keyB = t.keyC :=
  keyA_eq_keyB_and_keyB_eq_keyC_of_mem_support 5 g g pairing ht

end CSLibExtTest.Crypto.PublicKey.TripartiteDiffieHellman
