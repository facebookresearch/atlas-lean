/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Operational
import CSLibExt.Languages.LambdaCalculus.PlotkinPCF.Model

/-!
# Tests for PCF with the parallel conditional

Evaluation of small programs, the predecessor of `k_0` without a value, a program with two
different reducts that evaluate to the same constant, parallel or evaluated operationally and in
the standard model, the sequential conditional recovered from the parallel one, and an instance
where the operational preorder fails.
-/

namespace Cslib.Languages.LambdaCalculus.PlotkinPCF.Tests

open scoped CslibStlc
open Tm

/-- `(-1) ((+1) k_2)` evaluates to `k_2`. -/
example : EvalPA (app pred (app succ (num 2))) (num 2) :=
  ⟨.head (.predArg (.succNum 2)) (.single (.predNum 2)), .num 2⟩

/-- `Z k_0` evaluates to `tt`, and `Z k_3` to `ff`. -/
example : EvalPA (app isZero (num 0)) tt := ⟨.single .isZeroZero, .tt⟩

example : EvalPA (app isZero (num 3)) ff := ⟨.single (.isZeroSucc 2), .ff⟩

/-- `⊃ tt k_5 Ω` evaluates to `k_5`: the conditional does not evaluate its other branch. -/
example : EvalPA (app (app (app (cond .ι) tt) (num 5)) (omega Ty.ι)) (num 5) :=
  ⟨.single .condTT, .num 5⟩

/-- `(-1) k_0` has no reduct, unlike the predecessor of the single-ground-type PCF. -/
theorem pred_zero_normal (t : Tm [] Ty.ι) : ¬ Step (app pred (num 0)) t := by
  intro h
  cases h with
  | appL h => exact not_step_pred h
  | predArg h => exact not_step_num h

/-- So `(-1) k_0` has no value. -/
example (c : Program .ι) : ¬ EvalPA (app pred (num 0)) c := by
  rintro ⟨h, hc⟩
  rw [← h.eq_of_normal (pred_zero_normal)] at hc
  cases hc

/-- A program with two different reducts, by the rule `:⊃ tt M N → M` and by reduction inside
the second argument. -/
def twoWays : Program .ι := app (app (app (pcond .ι) tt) (app succ (num 0))) (num 1)

example : Step twoWays (app succ (num 0)) := .pcondTT

example : Step twoWays (app (app (app (pcond .ι) tt) (num 1)) (num 1)) :=
  .appL (.pcondLeft (.succNum 0))

example : (app succ (num 0) : Program .ι) ≠ app (app (app (pcond .ι) tt) (num 1)) (num 1) :=
  nofun

/-- The program uses the parallel conditional, so it is no PCF term; PCF reduction is
deterministic. -/
example : ¬ twoWays.IsSequential := fun h => h.1.1.1

example {t₁ t₂ : Program .ι} (h₁ : Step (app pred (app succ (num 2))) t₁)
    (h₂ : Step (app pred (app succ (num 2))) t₂) : t₁ = t₂ :=
  Step.deterministic (t := app pred (app succ (num 2))) ⟨trivial, trivial, trivial⟩ h₁ h₂

/-- Both reducts reach `k_1`, which is the only value of the program. -/
example : EvalPA twoWays (num 1) := ⟨.head .pcondTT (.single (.succNum 0)), .num 1⟩

example : EvalPA twoWays (num 1) :=
  ⟨.head (.appL (.pcondLeft (.succNum 0))) (.single (.pcondConst (.num 1))), .num 1⟩

example (c : Program .ι) (h : EvalPA twoWays c) : c = num 1 :=
  h.unique ⟨.head .pcondTT (.single (.succNum 0)), .num 1⟩

/-- Parallel or returns `tt` when either argument is `tt`, even if the other diverges. -/
example : EvalPA (app (app parallelOr (omega Ty.o)) tt) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single (.pcondConst .tt))), .tt⟩

example : EvalPA (app (app parallelOr tt) (omega Ty.o)) tt :=
  ⟨.head (.appL .beta) (.head .beta (.single .pcondTT)), .tt⟩

example : EvalPA (app (app parallelOr ff) ff) ff :=
  ⟨.head (.appL .beta) (.head .beta (.single .pcondFF)), .ff⟩

/-- In the standard model, parallel or is `tt` on `(tt, ⊥)` and `(⊥, tt)`, `ff` on `(ff, ff)`, and
`⊥` on `(ff, ⊥)` and `(⊥, ff)`. -/
example (η : Env []) : denote parallelOr η (Part.some true) Part.none = Part.some true := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η Part.none (Part.some true) = Part.some true := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η (Part.some false) (Part.some false) = Part.some false :=
  by rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η (Part.some false) Part.none = Part.none := by
  rw [denote_parallelOr_eq]; simp

example (η : Env []) : denote parallelOr η Part.none (Part.some false) = Part.none := by
  rw [denote_parallelOr_eq]; simp

/-- The denotation of `Ω` is `⊥`, and the parallel conditional at `⊥` with two different
branches is `⊥`. -/
example (η : Env []) : denote (omega Ty.ι) η = ⊥ := denote_omega η _

example (η : Env []) :
    denote (pcond .ι) η Part.none (Part.some 0) (Part.some 1) = Part.none :=
  pcondFun_none_of_ne (by simp)

example (η : Env []) :
    denote (pcond .ι) η Part.none (Part.some 4) (Part.some 4) = Part.some 4 :=
  pcondFun_none_of_eq _

/-- The sequential conditional, recovered from the parallel one, has its denotation. -/
example (η : Env []) : denote (condOfPcond .o) η = denote (cond .o) η := denote_condOfPcond η _

/-- `tt ⋢_PA ff`: the empty context separates them. -/
example : ¬ ApproxPA (tt : Tm [] Ty.o) ff := by
  intro h
  obtain ⟨hs, -⟩ := h .o .hole tt ⟨.refl, .tt⟩
  have := hs.eq_of_normal fun _ => not_step_ff
  cases this

example : ApproxPA (tt : Tm [] Ty.o) tt := ApproxPA.refl _

end Cslib.Languages.LambdaCalculus.PlotkinPCF.Tests
