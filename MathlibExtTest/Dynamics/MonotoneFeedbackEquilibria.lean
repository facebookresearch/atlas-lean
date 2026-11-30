/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.MonotoneFeedbackEquilibria

/-! # Tests for the fixed-point and equilibrium correspondence -/

namespace MonotoneFeedbackEquilibriaTest

open WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

variable (sys : IOSystem 0) (hX : sys.X = Set.univ) (hU : sys.U = Set.Ici 0)
  (hzero : sys.h 0 = 1)

-- In dimension zero every state and vector field value is zero. With output 1 and
-- nonnegative inputs, the fixed-point set is independently computed as {1}.
include hU hzero in
private theorem fixedPoints_eq :
    {u : ℝ | u ∈ sys.U ∧ sys.h (0 : Fin 0 → ℝ) = u} = {1} := by
  ext u
  simp only [Set.mem_ofPred_eq, hU, Set.mem_Ici, hzero, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.2.symm
  · rintro rfl
    exact ⟨zero_le_one, rfl⟩

include hX in
private theorem equilibria_eq :
    {x | x ∈ sys.X ∧ sys.f x (sys.h x) = 0} = {(0 : Fin 0 → ℝ)} := by
  ext x
  simp only [Set.mem_ofPred_eq, hX, Set.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

-- Check the bijection directly on the computed sets, without the theorem under test.
example : Set.BijOn (fun _ : ℝ => (0 : Fin 0 → ℝ))
    {u | u ∈ sys.U ∧ sys.h (0 : Fin 0 → ℝ) = u} {x | x ∈ sys.X ∧ sys.f x (sys.h x) = 0} := by
  rw [fixedPoints_eq sys hU hzero, equilibria_eq sys hX]
  exact Set.bijOn_singleton.mpr rfl

-- A client recovers the same concrete bijection from the characteristic API.
example (hmono : sys.IsMonotone)
    (hk : sys.IsNondegenerateCharacteristic (fun _ => 0)) :
    Set.BijOn (fun _ : ℝ => (0 : Fin 0 → ℝ)) {1} {0} := by
  rw [← fixedPoints_eq sys hU hzero, ← equilibria_eq sys hX]
  apply bijOn_fixedPoints_equilibria sys hmono hk
  intro x _
  rw [Subsingleton.elim x 0, hzero, hU]
  exact zero_le_one

end MonotoneFeedbackEquilibriaTest
