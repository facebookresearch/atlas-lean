/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.PKEWithCoins
import Mathlib.Tactic.NormNum

/-!
# Tests for public-key encryption with explicit coins

Two equally likely secret keys have different worst messages. The conditional error on a
worst message is one half (from one of the two coins), whether the failure is a rejection or a
wrong message. Checking both the attained threshold and a smaller one distinguishes averaging
keywise maxima from maximizing the averaged error for a fixed message.

A second example distinguishes injective encryption on two coins from a collision and checks
that spreadness does not constrain public keys outside key generation's support.
-/

namespace Cslib.Crypto.PublicKey.PKEWithCoinsTests

open Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators

private noncomputable def switching : PKEWithCoins Bool Unit Bool (Bool × Bool) Bool where
  gen := uniformOfFintype (Unit × Bool)
  enc _ m r := (m, r)
  dec sk c := if c.1 = sk ∧ c.2 = true then (if sk then some false else none) else some c.1

private theorem switching_error (sk m : Bool) :
    1 - ((switching.toPKEScheme.enc () m).map (switching.dec sk) (some m)).toReal =
      if sk = m then (1 / 2 : ℝ) else 0 := by
  change 1 - (((uniformOfFintype Bool).map (switching.enc () m)).map
    (switching.dec sk) (some m)).toReal = _
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases sk <;> cases m <;>
    norm_num [switching, Function.comp_def, uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_add]

private theorem switching_max (kp : Unit × Bool) :
    (Finset.univ.sup' Finset.univ_nonempty fun m =>
      1 - ((switching.toPKEScheme.enc kp.1 m).map (switching.dec kp.2) (some m)).toReal) = 1 / 2 := by
  obtain ⟨⟨⟩, sk⟩ := kp
  apply le_antisymm
  · apply Finset.sup'_le
    intro m _
    rw [switching_error]
    split <;> norm_num
  · refine Finset.le_sup'_of_le _ (Finset.mem_univ sk) ?_
    simp only [switching_error, eq_self, ite_true, le_refl]

private theorem switching_correct_iff (δ : ℝ) : switching.DeltaCorrect δ ↔ 1 / 2 ≤ δ := by
  change (∑' kp : Unit × Bool, (switching.gen kp).toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun m =>
      1 - ((switching.toPKEScheme.enc kp.1 m).map (switching.dec kp.2) (some m)).toReal)) ≤ δ ↔ _
  simp only [switching_max]
  simp only [switching, uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_bool, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
  norm_num

example : switching.DeltaCorrect (1 / 2) := (switching_correct_iff _).2 le_rfl

example : ¬ switching.DeltaCorrect (1 / 4) := by
  rw [switching_correct_iff]
  norm_num

private noncomputable def spreadToy (pk : Bool) : PKEWithCoins Unit Bool Unit Bool Bool where
  gen := PMF.pure (pk, ())
  enc k _ r := k && r
  dec _ _ := some ()

private theorem spreadToy_point (pk k c : Bool) :
    ((spreadToy pk).toPKEScheme.enc k () c).toReal =
      if k then (1 / 2 : ℝ) else if c then 0 else 1 := by
  change ((uniformOfFintype Bool).map ((spreadToy pk).enc k ()) c).toReal = _
  cases k
  · change ((uniformOfFintype Bool).map (Function.const Bool false) c).toReal = _
    rw [PMF.map_const]
    cases c <;> simp [PMF.pure_apply]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases c <;> norm_num [spreadToy, uniformOfFintype_apply, Fintype.card_bool]

private theorem spreadToy_spread_iff (pk : Bool) (γ : ℝ) :
    (spreadToy pk).GammaSpread γ ↔ (if pk then (1 / 2 : ℝ) else 1) ≤ (2 : ℝ) ^ (-γ) := by
  change (∀ kp ∈ (PMF.pure (pk, ())).support, ∀ m c,
    ((spreadToy pk).toPKEScheme.enc kp.1 m c).toReal ≤ (2 : ℝ) ^ (-γ)) ↔ _
  simp only [PMF.support_pure, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    simpa [spreadToy_point] using h () false
  · intro h m c
    cases m
    rw [spreadToy_point]
    cases pk <;> cases c <;> simp_all
    positivity

example : (spreadToy true).GammaSpread 1 := by
  rw [spreadToy_spread_iff]
  norm_num [Real.rpow_neg_one, one_div]

example : (spreadToy false).GammaSpread 0 := by
  rw [spreadToy_spread_iff]
  norm_num

example : ¬ (spreadToy false).GammaSpread 1 := by
  rw [spreadToy_spread_iff]
  norm_num [Real.rpow_neg_one]

private noncomputable def adversary : PubCPAAdversary Bool Unit (Bool × Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (false, true)
  guess _ c _ := c.1

-- Clients of the concrete experiment and the family-level security predicate.
example : pubCpaAdvantage switching.toPKEScheme adversary =
    advantage (pubCpaExp switching.toPKEScheme adversary true)
      (pubCpaExp switching.toPKEScheme adversary false) / 2 :=
  pubCpaAdvantage_eq _ _

example (S : ℕ → PKEWithCoins Bool Unit Bool (Bool × Bool) Bool)
    (Admissible : (ℕ → PubCPAAdversary Bool Unit (Bool × Bool) Unit) → Prop) : Prop :=
  PubCPASecure (fun n => (S n).toPKEScheme) (fun _ => Unit) Admissible

end Cslib.Crypto.PublicKey.PKEWithCoinsTests
