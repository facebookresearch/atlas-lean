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

private abbrev Signature : PFunctor.{0, 0} := ⟨Bool, fun _ => Unit⟩
private noncomputable abbrev Samples : SampleFam.{0} :=
  ⟨Unit, fun _ => Unit, fun _ => PMF.pure ()⟩
private noncomputable abbrev Program := (WithSample Samples Signature).FreeM (Bool × Unit)

private noncomputable def code (second : Bool) : Program :=
  queryThen false fun _ =>
    sampleThen (Smp := Samples) () fun _ =>
      queryThen second fun _ => pure (true, ())

-- The draw is free, so a cap of one suffices for each kind used once.
private theorem mixed_cap (k : Bool) : QueryKindBounded id k 1 (code true) := by
  cases k <;> simp [code, queryKindBounded_queryThen]

-- The same total number of queries fails when both belong to the capped kind.
private theorem repeated_over_cap : ¬ QueryKindBounded id false 1 (code false) := by
  simp [code, queryKindBounded_queryThen]

-- A private draw alone is allowed even at zero budget.
example (k : Bool) : QueryKindBounded (P := Signature) id k 0
    (sampleThen (Smp := Samples) () fun _ => pure (true, ())) := by simp

private noncomputable def leftGame (_ : Bool) : PMF Bool := PMF.pure false
private noncomputable def rightGame (_ : Bool) : PMF Bool := PMF.pure true

private theorem exact_gap (a : Bool) : advantage (leftGame a) (rightGame a) = 1 := by
  rw [advantage_eq_dist, leftGame, rightGame]
  apply dist_eq_one_of_disjoint_support
  simp

-- Both adversaries have the same query tree. Their machine deadlines are different.
private def timeWithin (slow : Bool) (t : ℕ) : Prop := (if slow then 4 else 3) ≤ t
private noncomputable def mixedCode (_ : Bool) := code true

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
