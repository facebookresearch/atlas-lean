/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LocallyIdentifiableSpecializations
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open HiddenInputSystem MvPolynomial

example (x s h : RatFunc ℚ) : ¬HasHiddenState RatFunc.X 1 x s h := by
  apply (orderSum_counterexample (b := RatFunc.X) (c := 1) ?_ (isAlgebraic_one) x s h).2.2
  have h := RatFunc.transcendental_X (K := ℚ)
  have eqA : (RatFunc.instAlgebraOfPolynomial ℚ ℚ) =
      (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) := Subsingleton.elim _ _
  rwa [eqA] at h

example : (X (true, 0) - X (false, 0) : MvPolynomial (Bool × ℕ) ℚ) ∉
    Ideal.span (Set.range (relation ℚ)) := by
  rw [← ker_outputJet]
  intro h
  change aeval (outputJet ℚ) _ = 0 at h
  have e := congrArg (eval (fun b : Bool => if b then (1 : ℚ) else 0)) h
  simp [outputJet] at e

example (i : ℕ) : relation ℚ (true, i) ∈ Ideal.span (Set.range (relation ℚ)) :=
  Ideal.subset_span ⟨(true, i), rfl⟩
