/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Identification.LinearSigma
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the generic linear Sigma protocol

Check the Schnorr, Okamoto and Chaum–Pedersen maps in additive coordinates over `ZMod 7`, and
apply `linearSigma_complete_specialSound_specialHVZK`: extraction from two Schnorr conversations,
accepting simulated conversations for a Chaum–Pedersen statement with no witness, and, for one
fair coin and `ZMod 2`, statistical zero knowledge with error `0`.
-/

namespace Cslib.Crypto.Identification

private abbrev F := ZMod 7

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private def scale (g : F) : F →ₗ[F] F :=
  (LinearMap.id : F →ₗ[F] F).smulRight g

/- Schnorr: `2 * 3 = 6`, `2 * 4 = 1`, and `4 + 5 * 3 = 5` modulo `7`.
The verifier's right-hand side is `1 + 5 * 6 = 3`; responses `5` and `6` give `3` and `5`. -/
private def schnorrMap (_ : F) : F →ₗ[F] F := scale 2

example : (linearSigma schnorrMap id).Rel 6 3 := by
  rw [linearSigma_rel_iff]
  decide

example : (linearSigma schnorrMap id).commit 6 3 4 = 1 := by
  rw [linearSigma_commit]
  decide

example : (linearSigma schnorrMap id).respond 6 3 4 5 = 5 := by
  rw [linearSigma_respond]
  decide

example : (linearSigma schnorrMap id).verify 6 1 5 5 = true := by
  rw [linearSigma_verify_eq_true_iff]
  decide

example : (linearSigma schnorrMap id).verify 6 1 5 6 = false := by
  simp only [Bool.eq_false_iff, ne_eq, linearSigma_verify_eq_true_iff]
  decide

/- With zero coins and zero challenge, the commitment and response are both zero. -/
example : (linearSigma schnorrMap id).commit 6 3 0 = 0 ∧
    (linearSigma schnorrMap id).respond 6 3 0 0 = 0 ∧
    (linearSigma schnorrMap id).verify 6 0 0 0 = true := by
  rw [linearSigma_commit, linearSigma_respond, linearSigma_verify_eq_true_iff]
  decide

/- Okamoto: the statement carries a choice of first base and a target. For bases `2, 3`,
the witness `(3, 4)` gives `4` and coins `(1, 5)` give `3`. Challenge `6` gives `(5, 1)`.
Changing the first base to `1` makes the witness map to `1`, not `4`. -/
private def okamotoMap (y : F × F) : F × F →ₗ[F] F :=
  (scale y.1).coprod (scale 3)

example : (linearSigma okamotoMap Prod.snd).Rel (2, 4) (3, 4) ∧
    ¬ (linearSigma okamotoMap Prod.snd).Rel (1, 4) (3, 4) ∧
    (linearSigma okamotoMap Prod.snd).commit (2, 4) (3, 4) (1, 5) = 3 ∧
    (linearSigma okamotoMap Prod.snd).respond (2, 4) (3, 4) (1, 5) 6 = (5, 1) ∧
    (linearSigma okamotoMap Prod.snd).verify (2, 4) 3 6 (5, 1) = true := by
  simp only [linearSigma_rel_iff, linearSigma_commit, linearSigma_respond,
    linearSigma_verify_eq_true_iff]
  decide

/- Chaum–Pedersen: `x ↦ (2 * x, 3 * x)` sends witness `3` to `(6, 2)` and coins `4` to
`(1, 5)`. With challenge `5`, response `5` verifies for `(6, 2)` but not for `(6, 3)`:
only the first coordinate of the verification equation holds for the latter target. -/
private def chaumPedersenMap (_ : F × F) : F →ₗ[F] F × F :=
  (scale 2).prod (scale 3)

example : (linearSigma chaumPedersenMap id).Rel (6, 2) 3 ∧
    (linearSigma chaumPedersenMap id).commit (6, 2) 3 4 = (1, 5) ∧
    (linearSigma chaumPedersenMap id).respond (6, 2) 3 4 5 = 5 ∧
    (linearSigma chaumPedersenMap id).verify (6, 2) (1, 5) 5 5 = true ∧
    (linearSigma chaumPedersenMap id).verify (6, 3) (1, 5) 5 5 = false := by
  simp only [Bool.eq_false_iff, ne_eq, linearSigma_rel_iff, linearSigma_commit,
    linearSigma_respond, linearSigma_verify_eq_true_iff]
  decide

/- A client can verify an honest run using just the projection laws and linearity. -/
example {q : ℕ} [Fact q.Prime] {Y V W : Type*} [Fintype V]
    [AddCommGroup V] [Module (ZMod q) V] [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]
    (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W) (y : Y) (x r : V) (c : ZMod q)
    (hx : (linearSigma ψ target).Rel y x) :
    (linearSigma ψ target).verify y ((linearSigma ψ target).commit y x r) c
      ((linearSigma ψ target).respond y x r c) = true := by
  rw [linearSigma_rel_iff] at hx
  rw [linearSigma_verify_eq_true_iff, linearSigma_commit, linearSigma_respond,
    map_add, LinearMap.map_smul, hx]

/- The standard Sigma-protocol sampler applies with no additional assumptions. -/
noncomputable example {q : ℕ} [Fact q.Prime] {Y V W : Type*} [Fintype V]
    [AddCommGroup V] [Module (ZMod q) V] [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]
    (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W) (y : Y) (x : V) : PMF (W × ZMod q × V) :=
  (linearSigma ψ target).transcript y x

/- Special soundness: the accepting Schnorr conversations `(1, 5, 5)` and `(1, 0, 4)` for the
statement `6` give the witness `(5 - 0)⁻¹ • (5 - 4) = 3`. -/
example : (linearSigma schnorrMap id).Rel 6 ((5 - 0 : F)⁻¹ • (5 - 4)) :=
  (linearSigma_complete_specialSound_specialHVZK schnorrMap id).2.1 6 1 5 5 0 4 (by decide)
    (by rw [linearSigma_verify_eq_true_iff]; decide)
    (by rw [linearSigma_verify_eq_true_iff]; decide)

example : (5 - 0 : F)⁻¹ • (5 - 4 : F) = 3 := by
  rw [show (5 - 0 : F) = 5 by decide, show (5 - 4 : F) = 1 by decide, smul_eq_mul, mul_one]
  exact inv_eq_of_mul_eq_one_right (by decide)

/- The simulator's conversations are accepting even for the Chaum–Pedersen statement `(6, 3)`,
which has no witness. -/
example : ¬ ∃ x, (linearSigma chaumPedersenMap id).Rel (6, 3) x := by
  simp only [linearSigma_rel_iff, not_exists]
  decide

example {az : (F × F) × F} (h : az ∈ (linearSigmaSim chaumPedersenMap id id (6, 3) 5).support) :
    (linearSigma chaumPedersenMap id).verify (6, 3) az.1 5 az.2 = true :=
  (linearSigma_complete_specialSound_specialHVZK chaumPedersenMap id).2.2.2.1 (6, 3) 5 az h

/- One fair coin gives an exactly uniform nonce in `ZMod 2`, so the protocol with that nonce is
statistically zero knowledge with error `2 * 0 = 0`. -/
private def coinNonce (b : Fin 1 → Bool) : ZMod 2 := if b 0 then 1 else 0

private def coinEquiv : (Fin 1 → Bool) ≃ ZMod 2 where
  toFun := coinNonce
  invFun z _ := decide (z = 1)
  left_inv := by decide
  right_inv := by decide

private def idMap (_ : ZMod 2) : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id

open scoped Cslib.Probability.PMF in
example : (linearSigmaSampled idMap id coinNonce).StatHVZK
    (SigmaProtocol.uniformChallengeSim (linearSigmaSim idMap id coinNonce)) 0 := by
  have h := ((linearSigma_complete_specialSound_specialHVZK idMap id).2.2.2.2 1 coinNonce 0
    (by
      rw [show ((Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Bool)).map coinNonce) =
          Cslib.Probability.PMF.uniformOfFintype (ZMod 2) from
        Cslib.Probability.PMF.uniformOfFintype_map_equiv coinEquiv, dist_self])).2
  simpa using h

end Cslib.Crypto.Identification
