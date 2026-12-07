/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame
import Mathlib.Tactic.NormNum

/-!
# Terminal-history regressions

Two different histories enter the same information set. A pure plan is shared across them;
behavior play can choose a different action distribution from that pure plan, while a
point mass on the complete pure plan preserves exactly its leaf distribution.
-/

open MathlibExt.GameTheory ExtensiveFormGame Finset

namespace ExtensiveFormGameTests

private abbrev Infos : Unit → Type := fun _ => Unit
private abbrev Acts : ∀ i, Infos i → Type := fun _ _ => Fin 2

private noncomputable def game : ExtensiveFormGame Unit Infos Acts :=
  .chance (PMF.pure (1 : Fin 2)) fun hidden =>
    .decision () () fun a => .terminal fun _ => (hidden.val : ℝ) + 2 * a.val

private def zeroPlan : ∀ i, PureStrategy Acts i := fun _ _ => 0
private def zeroLeaf : game.Leaf := ⟨1, ⟨0, PUnit.unit⟩⟩
private def oneLeaf : game.Leaf := ⟨1, ⟨1, PUnit.unit⟩⟩

private theorem pure_zero : game.pureDistribution zeroPlan = PMF.pure zeroLeaf := by
  simp only [game, pureDistribution, behaviorDistribution, zeroPlan, zeroLeaf, PMF.map,
    PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind]
  rfl

example : game.behaviorDistribution (fun _ _ => PMF.pure 1) = PMF.pure oneLeaf := by
  simp only [game, behaviorDistribution, oneLeaf, PMF.map, PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind]
  rfl

private theorem mixedProfile_zero :
    mixedProfileDistribution (fun _ : Unit => PMF.pure (zeroPlan ())) = PMF.pure zeroPlan := by
  classical
  ext s
  have h : s () = zeroPlan () ↔ s = zeroPlan := by
    refine ⟨fun h => funext fun i => ?_, fun h => congrFun h ()⟩
    cases i
    exact h
  simp [mixedProfileDistribution, PMF.ofFintype_apply, PMF.pure_apply, h]

example : game.mixedDistribution (fun _ : Unit => PMF.pure (zeroPlan ())) = PMF.pure zeroLeaf :=
  by rw [mixedDistribution, mixedProfile_zero, PMF.pure_bind, pure_zero]

example : game.toStrategicGame.payoff () zeroPlan = 1 := by
  classical
  change game.expectedPayoff (game.pureDistribution zeroPlan) () = 1
  rw [pure_zero]
  unfold expectedPayoff
  rw [Finset.sum_eq_single zeroLeaf]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    simp only [game, zeroLeaf, leafPayoff]
    norm_num
  · intro l _ hl
    rw [PMF.pure_apply_of_ne _ _ hl, ENNReal.toReal_zero, zero_mul]
  · simp

private noncomputable def fairCoin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def fairGame : ExtensiveFormGame Unit Infos Acts :=
  .chance fairCoin fun _ => .terminal fun _ => 5

private theorem fair_dist : fairGame.behaviorDistribution (fun _ _ => PMF.pure 0) =
    fairCoin.map (fun a => (⟨a, PUnit.unit⟩ : fairGame.Leaf)) := by
  simp only [fairGame, behaviorDistribution, PMF.map]
  apply congrArg fairCoin.bind
  funext a
  erw [PMF.pure_bind]
  rfl

example : fairGame.behaviorDistribution (fun _ _ => PMF.pure 0) ⟨1, PUnit.unit⟩ =
    ENNReal.ofReal (1 / 2) := by
  rw [fair_dist]
  erw [PMF.map_apply]
  simp [tsum_fintype, Fin.sum_univ_two, fairCoin]
  have h : (⟨1, PUnit.unit⟩ : fairGame.Leaf) ≠ ⟨0, PUnit.unit⟩ := by
    intro heq
    have hfirst := congrArg (fun l : fairGame.Leaf => (show Σ _ : Fin 2, PUnit from l).1) heq
    exact (by decide : (1 : Fin 2) ≠ 0) hfirst
  erw [ite_eq_right h, ite_eq_left rfl, zero_add]

end ExtensiveFormGameTests
