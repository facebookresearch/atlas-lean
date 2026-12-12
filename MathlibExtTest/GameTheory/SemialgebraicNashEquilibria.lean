/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SemialgebraicNashEquilibria
import Mathlib.Tactic.NormNum

/-!
# Tests for the semialgebraicity of Nash equilibrium sets

One player chooses `false`, at cost `0`, or `true`, at cost `1`.

* Its pure-deviation cost polynomials take the values `0` and `1` everywhere, and its
  expected-cost polynomial is the weight on `true`.
* The point mass on `false` is the weight vector of a mixed Nash equilibrium, and the point mass
  on `true` is not: deviating to `false` lowers the cost. No weight vector is that of a totally
  mixed equilibrium: the two pure actions never cost the same.
* Both sets are semialgebraic, and the first is closed.
-/

open Convexity Finset MathlibExt.GameTheory.MixedNashExistence MvPolynomial TauCeti

namespace MathlibExtTest.GameTheory.SemialgebraicNashEquilibria

/-- The costs: `0` for `false` and `1` for `true`. -/
noncomputable def c (_ : Unit) (s : Unit → Bool) : ℝ := if s () then 1 else 0

-- A sum over the pure profiles of the one player.
theorem sum_profiles (g : (Unit → Bool) → ℝ) :
    ∑ s : Unit → Bool, g s = g (fun _ => false) + g (fun _ => true) := by
  rw [← Fintype.sum_equiv (Equiv.funUnique Unit Bool).symm
    (fun b => g ((Equiv.funUnique Unit Bool).symm b)) g (fun _ => rfl)]
  simp only [Fintype.sum_bool]
  rw [add_comm]
  rfl

theorem eval_dev (x : (Σ _ : Unit, Bool) → ℝ) (a : Bool) :
    eval x (costPolynomial c () (some a)) = if a then 1 else 0 := by
  change eval (fun v : (Σ _ : Unit, Bool) => x ⟨v.1, v.2⟩) _ = _
  rw [eval_costPolynomial_some_eq_sum c (fun i b => x ⟨i, b⟩), Finset.sum_filter, sum_profiles]
  cases a <;> simp [c]

theorem eval_cur (x : (Σ _ : Unit, Bool) → ℝ) :
    eval x (costPolynomial c () none) = x ⟨(), true⟩ := by
  change eval (fun v : (Σ _ : Unit, Bool) => x ⟨v.1, v.2⟩) _ = _
  rw [eval_costPolynomial_none_eq_sum c (fun i b => x ⟨i, b⟩), sum_profiles]
  simp [c]

/-- The point mass on `false`. -/
noncomputable def pureFalse (v : Σ _ : Unit, Bool) : ℝ := if v.2 then 0 else 1

-- The point mass on `false` is the weight vector of a mixed Nash equilibrium.
example : pureFalse ∈ {x : (Σ _ : Unit, Bool) → ℝ | ∃ σ : ∀ _ : Unit, StdSimplex ℝ Bool,
    (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} := by
  rw [(mixedNash_totallyMixedNash_isSemialgebraic c).1, mem_basicClosedSet]
  refine ⟨fun k _ => ?_, by simp⟩
  rcases k with ⟨_, b⟩ | i | i | ⟨i, a⟩
  · cases b <;> simp [pureFalse]
  · simp [pureFalse, Fintype.univ_bool]
  · simp [pureFalse, Fintype.univ_bool]
  · cases i
    simp only [Sum.elim_inr]
    rw [map_sub, eval_dev, eval_cur]
    cases a <;> simp [pureFalse]

/-- The point mass on `true`. -/
noncomputable def pureTrue (v : Σ _ : Unit, Bool) : ℝ := if v.2 then 1 else 0

-- The point mass on `true` is not: deviating to `false` costs `0` instead of `1`.
example : pureTrue ∉ {x : (Σ _ : Unit, Bool) → ℝ | ∃ σ : ∀ _ : Unit, StdSimplex ℝ Bool,
    (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} := by
  rw [(mixedNash_totallyMixedNash_isSemialgebraic c).1, mem_basicClosedSet]
  rintro ⟨h, -⟩
  have := h (Sum.inr (Sum.inr (Sum.inr ⟨(), false⟩))) (mem_univ _)
  simp only [Sum.elim_inr] at this
  rw [map_sub, eval_dev, eval_cur] at this
  norm_num [pureTrue] at this

-- No weight vector is that of a totally mixed Nash equilibrium.
example : {x : (Σ _ : Unit, Bool) → ℝ | ∃ σ : ∀ _ : Unit, StdSimplex ℝ Bool,
    (∀ v, (σ v.1).weights v.2 = x v) ∧ IsTotallyMixedNash c σ} = ∅ := by
  rw [(mixedNash_totallyMixedNash_isSemialgebraic c).2.2.2.1]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ h
  have := h () false true
  rw [eval_dev, eval_dev] at this
  norm_num at this

-- The mixed Nash equilibria form a closed semialgebraic set.
example : IsSemialgebraic {x : (Σ _ : Unit, Bool) → ℝ | ∃ σ : ∀ _ : Unit, StdSimplex ℝ Bool,
      (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} ∧
    IsClosed {x : (Σ _ : Unit, Bool) → ℝ | ∃ σ : ∀ _ : Unit, StdSimplex ℝ Bool,
      (∀ v, (σ v.1).weights v.2 = x v) ∧ IsMixedNash (fun i s => -c i s) σ} :=
  ⟨(mixedNash_totallyMixedNash_isSemialgebraic c).2.1,
    (mixedNash_totallyMixedNash_isSemialgebraic c).2.2.1⟩

end MathlibExtTest.GameTheory.SemialgebraicNashEquilibria
