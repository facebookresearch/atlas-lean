/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProbabilityMassFunction.AbsorptionLaw

open MathlibExt.Probability.AbsorptionLaw

-- The identity kernel is graded by every grade: each state is absorbing.
example {S : Type*} (m : S → ℕ) : IsGraded (fun s : S => PMF.pure s) m := fun _ => Or.inl rfl

-- An absorbing state is its own absorption law.
example {S : Type*} (m : S → ℕ) (s : S) :
    absorbLaw (fun s : S => PMF.pure s) m s = PMF.pure s :=
  absorbLaw_of_pure rfl

-- A kernel that moves `1` to `0` and fixes `0` is graded by the identity, and the absorption
-- law from `1` is the point mass at `0`.
example : absorbLaw (fun s : ℕ => if s = 1 then PMF.pure 0 else PMF.pure s) id 1 =
    PMF.pure 0 := by
  have hK : IsGraded (fun s : ℕ => if s = 1 then PMF.pure 0 else PMF.pure s) id := by
    intro s
    by_cases hs : s = 1
    · subst hs; right; intro s' hs'; simp at hs'; simp [hs']
    · left; simp [hs]
  rw [absorbLaw_of_lt hK (fun s' hs' => by simp at hs'; simp [hs']), ite_eq_left rfl, PMF.pure_bind]
  exact absorbLaw_of_pure (by simp)
