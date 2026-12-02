/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.ConcreteSecurity
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.FrameworkTests

open Cslib.Crypto.Framework Cslib.Probability.PMF

private abbrev Signature := OracleSig Bool Unit
private noncomputable abbrev Samples : SampleFam.{0} := coinFam (PMF.pure ())
private noncomputable abbrev SigWithSample := WithSample Samples Signature
private noncomputable abbrev Program := SigWithSample.FreeM (Bool × Unit)

private def code (second : Bool) : Program :=
  .liftBind (.inl PUnit.unit) fun _ =>
    .liftBind (.inr false) fun _ => .liftBind (.inr second) fun _ => .pure (true, ())

private def counts (kind : Bool) : SigWithSample.A → Bool :=
  Sum.elim (fun _ => false) (fun q => decide (q = kind))

local notation "Cap(" k ", " q ", " c ")" => FreeM.CostBoundedWith (counts k) (fun _ _ => True) q c

-- One query of each kind fits the cap of one, even with a private draw between machine actions.
private theorem mixed_cap (k : Bool) : Cap(k, 1, code true) := by
  apply (FreeM.costBoundedWith_liftBind_of_free (Q := SigWithSample) (a := .inl PUnit.unit) rfl 1).2
  intro _
  cases k
  · apply (FreeM.costBoundedWith_liftBind_of_costly (Q := SigWithSample) (a := .inr false) rfl 0).2
    intro _
    apply (FreeM.costBoundedWith_liftBind_of_free (Q := SigWithSample) (a := .inr true) rfl 0).2
    intro _
    exact (FreeM.costBoundedWith_pure' 0 (true, ())).2 trivial
  · apply (FreeM.costBoundedWith_liftBind_of_free (Q := SigWithSample) (a := .inr false) rfl 1).2
    intro _
    apply (FreeM.costBoundedWith_liftBind_of_costly (Q := SigWithSample) (a := .inr true) rfl 0).2
    intro _
    exact (FreeM.costBoundedWith_pure' 0 (true, ())).2 trivial

private theorem repeated_over_cap : ¬ Cap(false, 1, code false) := by
  intro h
  have h' := (FreeM.costBoundedWith_liftBind_of_free (Q := SigWithSample) (a := .inl PUnit.unit) rfl 1).1 h ()
  have h'' := (FreeM.costBoundedWith_liftBind_of_costly (Q := SigWithSample) (a := .inr false) rfl 0).1 h' ()
  exact FreeM.not_costBoundedWith_zero_of_costly (Q := SigWithSample) (a := .inr false) rfl h''

private noncomputable def leftGame (_ : Bool) : PMF Bool := PMF.pure false
private noncomputable def rightGame (_ : Bool) : PMF Bool := PMF.pure true

private theorem exact_gap (a : Bool) : advantage (leftGame a) (rightGame a) = 1 := by
  rw [advantage_eq_dist, leftGame, rightGame]
  apply dist_eq_one_of_disjoint_support
  simp

-- Both adversaries have the same query tree. Their machine deadlines are different.
private def timeWithin (slow : Bool) (t : ℕ) : Prop := (if slow then 4 else 3) ≤ t
private def mixedCode (_ : Bool) := code true

example : ConcretelySecure leftGame rightGame timeWithin mixedCode id 2 1 0 :=
  concretelySecure_iff_counterexamples_exceed_budget.mpr fun a _ =>
    .inl (by cases a <;> simp [timeWithin])

example : ¬ ConcretelySecure leftGame rightGame timeWithin mixedCode id 3 1 (1 / 2) := by
  intro h
  have h' := concretelySecure_iff_counterexamples_exceed_budget.mp h false
    (by rw [exact_gap]; norm_num)
  rcases h' with ht | ⟨k, hq⟩
  · exact ht (by simp [timeWithin])
  · exact hq (mixed_cap k)

-- A fast adversary with an over-budget query kind does not enter the security bound.
example : ConcretelySecure leftGame rightGame timeWithin (fun _ => code false) id 3 1 0 :=
  concretelySecure_iff_counterexamples_exceed_budget.mpr fun _ _ =>
    .inr ⟨false, repeated_over_cap⟩

-- Client: a bound at the exact gap is enough for either adversary, but it is not negligible.
example : ConcretelySecure leftGame rightGame timeWithin mixedCode id 4 1 1 ∧
    ¬ NegligibleAdv (fun _ => advantage (leftGame false) (rightGame false)) := by
  constructor
  · exact concretelySecure_iff_counterexamples_exceed_budget.mpr fun a h =>
      (not_lt_of_ge (exact_gap a).le h).elim
  · simpa only [exact_gap] using not_negligibleAdv_const (δ := 1) (by norm_num)

end Cslib.Crypto.FrameworkTests
