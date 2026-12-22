/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryQuotient

open ControlTheory

private def byFirst : Setoid (Bool × Bool) where
  r x y := x.1 = y.1
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private def tick : Cslib.FLTS (Bool × Bool) Bool :=
  ⟨fun x u => (if u then !x.1 else x.1, !x.2)⟩

private theorem tick_congr : IsUpdateCongruence tick byFirst := by
  intro x y h u
  have he : x.1 = y.1 := h
  change (if u then !x.1 else x.1) = (if u then !y.1 else y.1)
  rw [he]

private theorem first_respects ⦃x y : Bool × Bool⦄ (h : byFirst.r x y) : x.1 = y.1 := h

-- Different hidden flags stay in the same class at every time under a common input.
example (input : ℕ → Bool) (n : ℕ) :
    byFirst.r (trajectory tick (false, false) input n) (trajectory tick (false, true) input n) :=
  tick_congr.trajectory_related (x := (false, false)) (y := (false, true)) rfl input n

-- The first input flips the observable bit; the second leaves it unchanged.
example : observations (quotientSystem tick byFirst tick_congr)
    (quotientObserve byFirst Prod.fst first_respects) (Quotient.mk byFirst (false, true))
    (fun n => n == 0) 2 = true := by
  refine (congrFun (observations_quotientSystem tick byFirst tick_congr Prod.fst first_respects
    (false, true) (fun n => n == 0)) 2).trans ?_
  rw [observations_apply]
  simp only [trajectory_succ, trajectory_zero]
  rfl

private def swapsCoordinates : Cslib.FLTS (Bool × Bool) Bool := ⟨fun x _ => (x.2, x.1)⟩

-- When the hidden flag can become observable, no quotient transition can commute.
example : ¬ ∃ T : Cslib.FLTS (Quotient byFirst) Bool,
    ∀ x u, T.tr (Quotient.mk byFirst x) u = Quotient.mk byFirst (swapsCoordinates.tr x u) := by
  intro h
  have hc := (exists_quotientSystem_iff swapsCoordinates byFirst).mp h
  have he : byFirst.r (false, false) (false, true) := rfl
  have hbad : false = true := hc he false
  exact Bool.noConfusion hbad
