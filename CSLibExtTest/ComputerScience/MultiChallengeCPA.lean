/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MultiChallengeCPA

/-!
# Tests for multi-challenge left-or-right CPA security

A cipher that sends Boolean messages in the clear exercises ordinary encryption at
challenge bound zero, a distinguishing single challenge, interleaved adaptive queries,
and an unreached selected index. Both challenge bits and unused dummy ciphertexts are
checked explicitly.
-/

namespace CSLibExtTest.ComputerScience.MultiChallengeCPA

open Cslib.Crypto.Framework

private noncomputable def plain : SymmEncScheme Bool Unit Bool where
  gen := PMF.pure ()
  enc _ m := PMF.pure m
  dec _ c := some c

private noncomputable def ordinaryOnly : MultiCPAAdversary Bool Bool Unit where
  coins := PMF.pure ()
  run _ := .liftBind (.inl true) fun x => .pure x

private noncomputable def one : MultiCPAAdversary Bool Bool Unit where
  coins := PMF.pure ()
  run _ := .liftBind (.inl false) fun x =>
    .liftBind (.inr (x, true)) fun y => .pure y

private noncomputable def adaptive : MultiCPAAdversary Bool Bool Unit where
  coins := PMF.pure ()
  run _ := .liftBind (.inl false) fun x =>
    .liftBind (.inr (x, true)) fun y =>
      .liftBind (.inl y) fun z =>
        if z then
          .liftBind (.inr (false, true)) fun w =>
            .liftBind (.inl w) fun t => .pure t
        else .pure false

private theorem ordinaryOnly_bounded : ordinaryOnly.ChallengeBounded 0 := by
  intro r x
  trivial

private theorem one_bounded : one.ChallengeBounded 1 := by
  intro r x y
  trivial

private theorem adaptive_bounded : adaptive.ChallengeBounded 2 := by
  intro r
  simp only [adaptive, IsChallengeBounded]
  intro x y z
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte, IsChallengeBounded]
  intro w t
  trivial

example (b : Bool) : multiCpaExp plain ordinaryOnly b = PMF.pure true := by
  simp only [multiCpaExp, plain, ordinaryOnly, PMF.pure_bind, multiCpaSimulate,
    FreeM.evalPMF_liftBind, FreeM.evalPMF_pure']

example : guessAdvantage (multiCpaGame plain ordinaryOnly) = 0 := by
  apply le_antisymm
  · simpa using multiCpaAdvantage_le plain ordinaryOnly 0 false ordinaryOnly_bounded
  · exact abs_nonneg _

private theorem one_exp (b : Bool) : multiCpaExp plain one b = PMF.pure b := by
  cases b <;>
    simp only [multiCpaExp, plain, one, PMF.pure_bind, multiCpaSimulate,
      FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', pick_false, pick_true]

private theorem adaptive_exp (b : Bool) : multiCpaExp plain adaptive b = PMF.pure b := by
  cases b <;>
    simp only [multiCpaExp, plain, adaptive, PMF.pure_bind, multiCpaSimulate,
      FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', pick_false, pick_true,
      Bool.false_eq_true, ↓reduceIte]

example : guessAdvantage (multiCpaGame plain one) = 1 / 2 := by
  rw [multiCpaGame, guessAdvantage_bitGame, one_exp, one_exp]
  norm_num [advantage]

example : (1 : ℝ) / 2 ≤ cpaAdvantage plain (multiCpaReduction one 1 false) := by
  have h := multiCpaAdvantage_le plain one 1 false one_bounded
  rw [multiCpaGame, guessAdvantage_bitGame, one_exp, one_exp] at h
  norm_num [advantage] at h ⊢
  exact h

example : guessAdvantage (multiCpaGame plain adaptive) = 1 / 2 := by
  rw [multiCpaGame, guessAdvantage_bitGame, adaptive_exp, adaptive_exp]
  norm_num [advantage]

example : (1 : ℝ) / 4 ≤ cpaAdvantage plain (multiCpaReduction adaptive 2 true) := by
  have h := multiCpaAdvantage_le plain adaptive 2 true adaptive_bounded
  rw [multiCpaGame, guessAdvantage_bitGame, adaptive_exp, adaptive_exp] at h
  norm_num [advantage] at h
  linarith

private noncomputable def fixed (A : MultiCPAAdversary Bool Bool Unit)
    (j : ℕ) (dummy : Bool) : CPAAdversary Bool Bool Unit where
  coins := PMF.pure ()
  run r := multiCpaPlant dummy j (A.run r)

example (dummy b : Bool) : cpaExp plain (fixed one 0 dummy) b = PMF.pure b := by
  cases b <;>
    simp only [cpaExp, plain, fixed, one, multiCpaPlant, multiCpaSimulate,
      FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', PMF.pure_bind, pick_false, pick_true]

example (dummy b : Bool) : cpaExp plain (fixed one 1 dummy) b = PMF.pure true := by
  simp only [cpaExp, plain, fixed, one, multiCpaPlant,
    FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', PMF.pure_bind]

example (dummy b : Bool) : cpaExp plain (fixed adaptive 0 dummy) b = PMF.pure false := by
  cases b <;>
    simp only [cpaExp, plain, fixed, adaptive, multiCpaPlant, multiCpaSimulate,
      FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', PMF.pure_bind, pick_false, pick_true,
      Bool.false_eq_true, ↓reduceIte]

example (dummy b : Bool) : cpaExp plain (fixed adaptive 1 dummy) b = PMF.pure b := by
  cases b <;>
    simp only [cpaExp, plain, fixed, adaptive, multiCpaPlant, multiCpaSimulate,
      FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', PMF.pure_bind, pick_false, pick_true,
      ↓reduceIte]

example (dummy b : Bool) : cpaExp plain (fixed adaptive 2 dummy) b = PMF.pure true := by
  simp only [cpaExp, plain, fixed, adaptive, multiCpaPlant,
    FreeM.evalPMF_liftBind, FreeM.evalPMF_pure', PMF.pure_bind,
    ↓reduceIte]

example (dummy : Bool) :
    multiCpaPlant dummy 0 (.pure true : OracleComp (Bool ⊕ (Bool × Bool)) Bool Bool) =
      .pure ((dummy, dummy), fun _ => .pure true) := rfl

end CSLibExtTest.ComputerScience.MultiChallengeCPA
