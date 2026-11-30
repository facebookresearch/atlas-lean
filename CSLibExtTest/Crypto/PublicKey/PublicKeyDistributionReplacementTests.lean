/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.PublicKeyDistributionReplacement

/-! # Public-key distribution replacement regression tests -/

namespace Cslib.Crypto.Framework

private noncomputable def toyEnc (pk m : Bool) : PMF Bool := PMF.pure (pk && m)

private noncomputable def toyScheme {SK : Type*} (keys : PMF (Bool × SK)) :
    PKEScheme Bool Bool SK Bool where
  gen := keys
  enc := toyEnc
  dec _ _ := none

private noncomputable def toyAdversary : PubCPAAdversary Bool Bool Bool Unit where
  coins := PMF.pure ()
  choose pk _ := (!pk, pk)
  guess pk c _ := if pk then c else true

private noncomputable def revealing := toyScheme (PMF.pure (true, ()))

private noncomputable def masking := toyScheme (PMF.pure (false, false))

private noncomputable def samePublicKey := toyScheme (PMF.pure (true, true))

-- For the revealing key the guess is the challenge bit. For the masking key it is always true.
private theorem toy_guess (pk b : Bool) :
    (toyAdversary.coins.bind fun r => (toyEnc pk (pick (toyAdversary.choose pk r) b)).map
      fun c => toyAdversary.guess pk c r) = PMF.pure (if pk then b else true) := by
  cases pk <;> cases b <;> simp [toyAdversary, toyEnc, PMF.pure_map]

private theorem toy_exp {SK : Type*} (pk : Bool) (sk : SK) (b : Bool) :
    pubCpaExp (toyScheme (PMF.pure (pk, sk))) toyAdversary b =
      PMF.pure (if pk then b else true) := by
  simpa only [pubCpaExp_eq_bind_publicKey, toyScheme, PMF.pure_map, PMF.pure_bind]
    using toy_guess pk b

private theorem keyTest_winProb (pk : Bool) : winProb (pubCpaKeyTest toyEnc toyAdversary pk) =
    if pk then 1 else 1 / 2 := by
  rw [pubCpaKeyTest_eq_bitGame, winProb_bitGame, toy_guess, toy_guess]
  cases pk <;> norm_num [winProb_pure]

example : winProb (pubCpaGame revealing toyAdversary) = 1 := by
  simp only [pubCpaGame_eq_bind_publicKey, revealing, toyScheme, PMF.pure_map, PMF.pure_bind]
  simpa using keyTest_winProb true

example : winProb (pubCpaGame masking toyAdversary) = 1 / 2 := by
  simp only [pubCpaGame_eq_bind_publicKey, masking, toyScheme, PMF.pure_map, PMF.pure_bind]
  simpa using keyTest_winProb false

private theorem normalized_toy_adv {SK : Type*} (pk : Bool) (sk : SK) :
    2 * pubCpaAdvantage (toyScheme (PMF.pure (pk, sk))) toyAdversary = if pk then 1 else 0 := by
  rw [pubCpaAdvantage_eq, toy_exp, toy_exp]
  cases pk
  · norm_num [advantage_self]
  · rw [advantage_eq_dist, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
    norm_num [PMF.pure_apply]

private theorem keyTest_trueMass (pk : Bool) :
    ((pubCpaKeyTest toyEnc toyAdversary pk) true).toReal = if pk then 1 else 1 / 2 := by
  let G := pubCpaKeyTest toyEnc toyAdversary pk
  have h := congrArg ENNReal.toReal (apply_true_add_apply_false G)
  rw [ENNReal.toReal_add (G.apply_ne_top _) (G.apply_ne_top _), ENNReal.toReal_one,
    toReal_apply_false, keyTest_winProb] at h
  linarith

private noncomputable def toyKeyAdv {SK₀ SK₁ : Type*}
    (S₀ : PKEScheme Bool Bool SK₀ Bool) (S₁ : PKEScheme Bool Bool SK₁ Bool) : ℝ :=
  advantage ((S₀.gen.map Prod.fst).bind (pubCpaKeyTest toyEnc toyAdversary))
    ((S₁.gen.map Prod.fst).bind (pubCpaKeyTest toyEnc toyAdversary))

-- Disjoint key supports: the normalized CPA gap is 1 and the distinguishing gap is 1/2.
example : |2 * pubCpaAdvantage revealing toyAdversary - 2 * pubCpaAdvantage masking toyAdversary| =
    1 := by
  norm_num [revealing, masking, normalized_toy_adv]

example : toyKeyAdv revealing masking = 1 / 2 := by
  simp only [toyKeyAdv, revealing, masking, toyScheme, PMF.pure_map, PMF.pure_bind]
  rw [advantage_eq_dist, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
  norm_num [keyTest_trueMass, toReal_apply_false, keyTest_winProb]

-- Equal public-key marginals but different secret keys: both gaps are zero.
example : |2 * pubCpaAdvantage revealing toyAdversary -
    2 * pubCpaAdvantage samePublicKey toyAdversary| = 0 := by
  norm_num [revealing, samePublicKey, normalized_toy_adv]

example : toyKeyAdv revealing samePublicKey = 0 := by
  simp [toyKeyAdv, revealing, samePublicKey, toyScheme, PMF.pure_map, PMF.pure_bind]

-- A client can use the pointwise bound for constant families, with either order of the worlds.
example : |2 * pubCpaAdvantage masking toyAdversary - 2 * pubCpaAdvantage revealing toyAdversary| ≤
    2 * toyKeyAdv masking revealing :=
  (pubCpaAdvantage_key_replacement (fun _ => masking) (fun _ => revealing) (fun _ => rfl)
    (fun _ => toyAdversary)).1 0

-- A client can specialize the negligible-gap consequence to equal-marginal constant families.
example : NegligibleAdv (fun _ => |2 * pubCpaAdvantage revealing toyAdversary -
    2 * pubCpaAdvantage samePublicKey toyAdversary|) := by
  apply (pubCpaAdvantage_key_replacement (fun _ => revealing) (fun _ => samePublicKey)
    (fun _ => rfl) (fun _ => toyAdversary)).2
  refine negligibleAdv_zero.mono fun _ => ?_
  change toyKeyAdv revealing samePublicKey ≤ 0
  simp [toyKeyAdv, revealing, samePublicKey, toyScheme, PMF.pure_map, PMF.pure_bind]

end Cslib.Crypto.Framework
