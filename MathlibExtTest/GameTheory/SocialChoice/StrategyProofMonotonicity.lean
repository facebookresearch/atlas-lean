/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for strategy-proofness and monotonicity

* A constant social choice function is strategy-proof, so it is single-voter monotone and, with
  finitely many voters, Maskin monotone.
* With one voter and two alternatives, choosing the alternative the voter ranks last is not
  strategy-proof, so it is neither single-voter nor Maskin monotone.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.StrategyProofMonotonicity

open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

-- A constant social choice function is strategy-proof.
theorem isStrategyProof_const {Alt Voter : Type*} (a : Alt) :
    IsStrategyProof (fun _ : Profile Alt Voter => a) :=
  fun p₁ i _ _ h => (p₁ i).irrefl a h

example {Alt Voter : Type*} [Finite Voter] (a : Alt) :
    IsSingleVoterMonotone (fun _ : Profile Alt Voter => a) ∧
      IsMaskinMonotone (fun _ : Profile Alt Voter => a) :=
  ⟨((isStrategyProof_iff_monotone _).1.mp (isStrategyProof_const a)),
    ((isStrategyProof_iff_monotone _).2 inferInstance).mp (isStrategyProof_const a)⟩

-- The two rankings of two alternatives: `ranking c` ranks `c` first.
def ranking (c : Bool) : StrictTotalOrder Bool :=
  StrictTotalOrder.mk (fun x y => x = c ∧ y = !c)
    (fun a h => by cases a <;> cases c <;> simp_all)
    (fun h1 h2 => by simp_all)
    (fun {a b} h => by cases a <;> cases b <;> cases c <;> simp_all)

open Classical in
-- With one voter, choose the alternative that the voter ranks last.
noncomputable def worst : SocialChoiceFunction Bool Unit := fun p =>
  if (p ()).lt true false then false else true

theorem worst_ranking (c : Bool) : worst (fun _ => ranking c) = !c := by
  cases c <;> simp [worst, ranking, StrictTotalOrder.lt, StrictTotalOrder.mk]

-- The voter who ranks `true` first gets `false`, and gets `true` by reporting the other ranking.
theorem not_isStrategyProof_worst : ¬ IsStrategyProof worst := by
  intro h
  apply h (fun _ => ranking true) () (fun _ => ranking false) (fun j hj => absurd rfl hj)
  rw [worst_ranking, worst_ranking]
  simp [ranking, StrictTotalOrder.lt, StrictTotalOrder.mk]

example : ¬ IsSingleVoterMonotone worst ∧ ¬ IsMaskinMonotone worst :=
  ⟨fun h => not_isStrategyProof_worst ((isStrategyProof_iff_monotone _).1.mpr h),
    fun h => not_isStrategyProof_worst (((isStrategyProof_iff_monotone _).2 inferInstance).mpr h)⟩

end MathlibExtTest.GameTheory.SocialChoice.StrategyProofMonotonicity
