/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.MultiDDH
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Regression checks for multi-DDH from DDH

All in the group `Multiplicative (ZMod 3)` of prime order 3 with generator `g = ofAdd 1`.

* The distinguisher `isDH`, for one secret and one pair (`s = p = 1`), outputs whether its triple
  `(u 0, v 0 0, w 0 0)` is a Diffie–Hellman triple. It outputs `true` on all `9` samples of the
  real experiment and on the `9` samples of the random one with `γ = α β`, among `27`: its
  advantage is `2/3`. The bound of `multiDDHAdvantage_le` then forces the DDH distinguisher made
  from it to have advantage at least `1/3`.
* With no secrets (`s = 0`) the two experiments agree, and the bound reads `0 ≤ 0`.
* The reduction with hybrid index `1` gives its first input to the distinguisher as `u 1`, and
  row `0` is a random row: with `α 0 = 2`, `β 0 0 = 0` and `γ 0 0 = 1` it has `w 0 0 = g`, where a
  real row would have `g ^ (2 * 0) = 1`.
* For the constant family `n ↦ Multiplicative (ZMod 3)`, `isDH` has advantage `2/3` at every `n`,
  which is not negligible, so the conclusion of the asymptotic statement is not trivially true.
-/

namespace Cslib.Crypto.PublicKey.MultiDDH

open Cslib.Crypto.Framework

private abbrev G₃ := Multiplicative (ZMod 3)
private abbrev g : G₃ := Multiplicative.ofAdd 1

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem generating (X : G₃) : X ∈ Subgroup.zpowers g := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨X.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, show (g.toAdd : ZMod 3) = 1 from rfl, zsmul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem order_three : Fintype.card G₃ = 3 := by simp [G₃, ZMod.card]

-- Whether the triple of the only row and column is a Diffie–Hellman triple.
private def isDH (u : Fin 1 → G₃) (v w : Fin 1 → Fin 1 → G₃) (_ : Unit) : Bool :=
  decide (∃ a : ZMod 3, u 0 = gpow g a ∧ w 0 0 = gpow (v 0 0) a)

private theorem winProb_real_isDH : winProb (multiDDHReal 3 g isDH) = 1 := by
  rw [multiDDHReal, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : (Fin 1 → ZMod 3) × (Fin 1 → Fin 1 → ZMod 3) × Unit =>
      isDH (fun i => gpow g (ω.1 i)) (fun i j => gpow g (ω.2.1 i j))
        (fun i j => gpow g (ω.1 i * ω.2.1 i j)) ω.2.2 = true).card = 9 := by
    decide
  rw [h]
  simp [ZMod.card]

private theorem winProb_rand_isDH : winProb (multiDDHRand 3 g isDH) = 1 / 3 := by
  rw [multiDDHRand, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : (Fin 1 → ZMod 3) × (Fin 1 → Fin 1 → ZMod 3) ×
      (Fin 1 → Fin 1 → ZMod 3) × Unit =>
      isDH (fun i => gpow g (ω.1 i)) (fun i j => gpow g (ω.2.1 i j))
        (fun i j => gpow g (ω.2.2.1 i j)) ω.2.2.2 = true).card = 9 := by
    decide
  rw [h]
  simp [ZMod.card]
  norm_num

private theorem multiDDHAdvantage_isDH : multiDDHAdvantage 3 g isDH = 2 / 3 := by
  have h₁ := winProb_real_isDH
  have h₂ := winProb_rand_isDH
  rw [winProb] at h₁ h₂
  rw [multiDDHAdvantage, h₁, h₂]
  norm_num

/-- The bound for `isDH`: the DDH distinguisher made from it has advantage at least `1/3`. -/
example : 1 / 3 ≤ ElGamal.ddhAdvantage 3 g (ddhOfMultiDDH 3 g isDH) := by
  have h := multiDDHAdvantage_le generating order_three isDH
  rw [multiDDHAdvantage_isDH] at h
  norm_num at h
  linarith

/-- With no secrets, the multi-DDH advantage is `0`. -/
example (D : (Fin 0 → G₃) → (Fin 0 → Fin 2 → G₃) → (Fin 0 → Fin 2 → G₃) → Unit → Bool) :
    multiDDHAdvantage 3 g D = 0 := by
  have h := multiDDHAdvantage_le generating order_three D
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero] at h
  exact le_antisymm h (abs_nonneg _)

/-- With hybrid index `1`, the reduction gives its first input to the distinguisher as `u 1`, and
row `0` is a random row: `u 0 = g ^ α 0` and `w 0 0 = g ^ γ 0 0 = g`, where a real row would have
`w 0 0 = g ^ (α 0 * β 0 0) = 1`. -/
example : ddhOfMultiDDH 3 g (fun (u : Fin 2 → G₃) (_ : Fin 2 → Fin 1 → G₃) (w : Fin 2 → Fin 1 → G₃)
      (_ : Unit) => decide (u 1 = g ∧ u 0 = gpow g (2 : ZMod 3) ∧ w 0 0 = g))
    g 1 1 (1, fun _ => (0, 0), fun _ => 2, fun _ _ => 0, fun _ _ => 1, ()) = true := by
  decide

/-- For the constant family `n ↦ G₃`, with one description, `isDH` has advantage `2/3` at every
`n`, which is not negligible. -/
example : ¬ AsymptoticallySecure
    (fun _ (A : Unit → (Fin 1 → G₃) → (Fin 1 → Fin 1 → G₃) → (Fin 1 → Fin 1 → G₃) → Unit →
      Bool) =>
      advantage ((PMF.pure ()).bind fun d => multiDDHReal 3 g (A d))
        ((PMF.pure ()).bind fun d => multiDDHRand 3 g (A d)))
    (fun A => A = fun _ _ => isDH) := by
  intro h
  refine not_negligibleAdv_const (δ := 2 / 3) (by norm_num) ?_
  have := h (fun _ _ => isDH) rfl
  simp only [PMF.pure_bind, advantage, winProb_real_isDH, winProb_rand_isDH] at this
  norm_num at this
  exact this

end Cslib.Crypto.PublicKey.MultiDDH
