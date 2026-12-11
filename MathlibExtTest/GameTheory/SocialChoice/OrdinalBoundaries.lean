/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.MayIndependence
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Binary indifference and restricted range

May permits indifference both in individual ballots and in the social outcome. By contrast,
a constant choice rule always returns one alternative, however many are available.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.OrdinalBoundaries

open MathlibExt.GameTheory.SocialChoice
open scoped BigOperators

local notation "Vote" => Set.Icc (-1 : ℤ) 1

/-- On a finite electorate, anonymity, neutrality and single-voter positive responsiveness
characterize signed majority, with ties returning zero. Source: May (1952), pp. 681–682. -/
public theorem may_single_change_iff {V : Type*} [Fintype V] (D : (V → Vote) → Vote) :
    (May.IsAnonymous D ∧ May.IsNeutral D ∧ May.IsPositivelyResponsive D) ↔ D = May.majority := by
  rw [May.isPositivelyResponsive_iff]
  constructor
  · intro h
    have hh := (may_majority_iff D).1 h
    exact funext (fun p => Subtype.ext (hh p))
  · rintro rfl
    exact (may_majority_iff _).2 fun _ => rfl

-- The person who was indifferent moves to +1: a tie becomes a strict win.
example : let t : Fin 3 → Vote := ![⟨1, by decide⟩, ⟨-1, by decide⟩, ⟨0, by decide⟩];
    (May.majority t : ℤ) = 0 ∧
    (May.majority (Function.update t 2 ⟨1, by decide⟩) : ℤ) = 1 := by decide +kernel

open GibbardSatterthwaiteWanted in
/-- Always choosing `0` prevents manipulation, but neither reaches `1` nor follows any fixed
voter at every profile. Source: Nisan (2007), §9.2.4, Theorem 9.8 (range boundary). -/
public theorem constant_choice_boundary (V : Type*) :
    let F : SocialChoiceFunction (Fin 3) V := fun _ => 0
    IsStrategyProof F ∧ ¬ IsOnto F ∧ ¬ IsDictatorial F := by
  refine ⟨fun p i _ _ => (p i).irrefl _, ?_, ?_⟩
  · intro h
    obtain ⟨_, hbad⟩ := h 1
    exact (by decide : (0 : Fin 3) ≠ 1) hbad
  · rintro ⟨d, hd⟩
    have hbad := hd (fun _ => CondorcetCycle.cycOrder 1) 1 (by decide : (1 : Fin 3) ≠ 0)
    exact (by decide : ¬ CondorcetCycle.crank 1 0 < CondorcetCycle.crank 1 1) hbad

end MathlibExtTest.GameTheory.SocialChoice.OrdinalBoundaries
