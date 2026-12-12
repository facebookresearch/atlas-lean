/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LocallyIdentifiableSpecializations

open HiddenInputSystem MvPolynomial

-- Exercise both sides on one field. In particular, a permanently zero hidden velocity would
-- fail this test with `u=1`, even if a negative test for a specialization still succeeded.
example : HasHiddenState (coordinate 0) (coordinate 0) (coordinate 1) (coordinate 2)
    (coordinate 3) ∧ ¬HasHiddenState (coordinate 0) 1 (coordinate 1) (coordinate 2)
      (coordinate 3) :=
  ⟨generic_identity_and_obstruction.2.1, generic_identity_and_obstruction.2.2 1 isAlgebraic_one⟩

example : ∃ D : @Derivation ℚ StateField StateField _ _ _ DivisionRing.toRatAlgebra
    Semiring.toModule Algebra.toModule, D (coordinate 3) = 1 := by
  obtain ⟨D, _, _, _, _, hh⟩ := exists_generic_time_derivation 1 0
  exact ⟨D, by simpa using hh⟩

example : (X (true, 0) - X (false, 0) : MvPolynomial (Bool × ℕ) ℚ) ∉
    Ideal.span (Set.range (relation ℚ)) := by
  rw [← ker_outputJet]
  intro h
  change aeval (outputJet ℚ) _ = 0 at h
  have e := congrArg (eval (fun b : Bool => if b then (1 : ℚ) else 0)) h
  simp [outputJet] at e

-- The second equation is first order in maximum output order but degree one in the
-- order-zero leader of the second block. Its first derivative is not itself reduced.
example : IsMonicLinearBlockLeader (relation ℚ (true,0)) (true,0) ∧
    ¬ReducedAtLinearLeader (relation ℚ (true,1)) (true,0) := by
  refine ⟨block_characteristic_presentation.2.2.1, ?_⟩
  intro hr
  have hm : (true, 1) ∈ (relation ℚ (true,1)).vars := by
    simp [relation, vars_sub_of_disjoint]
  exact Nat.not_lt_zero _ (hr _ hm rfl)

example (i : ℕ) : relation ℚ (true, i) ∈ Ideal.span (Set.range (relation ℚ)) :=
  Ideal.subset_span ⟨(true, i), rfl⟩
