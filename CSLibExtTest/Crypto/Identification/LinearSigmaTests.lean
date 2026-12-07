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

Check the Schnorr, Okamoto and Chaum–Pedersen maps in additive coordinates over `ZMod 7`.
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

end Cslib.Crypto.Identification
