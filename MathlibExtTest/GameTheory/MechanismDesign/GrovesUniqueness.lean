/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness
import Mathlib.Tactic.NormNum

/-!
# Tests for the uniqueness of Groves payments

* The Clarke mechanism meets the hypotheses of the Green–Laffont theorem.
* With one agent and infinitely many alternatives, no outcome rule maximizes the welfare at every
  valuation profile.
* For one agent and two alternatives, the welfare maximizer that adds a charge of `1 / 4` on
  `false` to the zero payments, which is incentive compatible on integral valuations, is not
  incentive compatible on real valuations: by the Green–Laffont theorem its payments would be
  Groves payments, which for one agent are constant.
* The example on a disconnected domain exists for two agents.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.GrovesUniqueness

open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness
open MathlibExt.GameTheory.MechanismDesign.VCG Finset

-- The Clarke mechanism meets the hypotheses of the Green–Laffont theorem.
example {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    {f : (ι → A → ℝ) → A} (hf : ∀ v a, welfare v a ≤ welfare v (f v)) :
    ∃ h : ι → (ι → A → ℝ) → ℝ, IndependentOfOwn h ∧
      grovesPayment f clarkePivot = grovesPayment f h :=
  exists_grovesPayment_of_isIncentiveCompatible hf (isIncentiveCompatible_clarke hf)

/-- With one agent and infinitely many alternatives, no outcome rule maximizes the welfare at
every valuation profile. -/
example (f : (Unit → ℕ → ℝ) → ℕ) : ¬ ∀ v a, welfare v a ≤ welfare v (f v) := fun hf => by
  have := finite_of_forall_welfare_le hf
  exact not_finite ℕ

-- The welfare maximizer for one agent and two alternatives, ties going to `true`.
private noncomputable def rule (v : Unit → Bool → ℝ) : Bool :=
  if v () true < v () false then false else true

-- The extra charge of `1 / 4` on `false`.
private noncomputable def charge (v : Unit → Bool → ℝ) (_ : Unit) : ℝ :=
  if rule v = false then 1 / 4 else 0

private theorem rule_max (v : Unit → Bool → ℝ) (a : Bool) : welfare v a ≤ welfare v (rule v) := by
  simp only [welfare, univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, rule]
  split_ifs with h
  · cases a
    · exact le_rfl
    · exact h.le
  · cases a
    · exact not_lt.1 h
    · exact le_rfl

-- On real valuations the extra charge is not incentive compatible.
example : ¬ IsIncentiveCompatible rule charge := by
  intro hic
  obtain ⟨h, hh, he⟩ := exists_grovesPayment_of_isIncentiveCompatible rule_max hic
  -- With one agent, the others' welfare is `0`, so the charge is the pivot term.
  have hc : ∀ v, charge v () = h () v := by
    intro v
    have := congrFun (congrFun he v) ()
    simpa [grovesPayment, othersWelfare] using this
  -- The pivot term is constant, as every profile is an update of any other.
  have hconst : ∀ v w : Unit → Bool → ℝ, h () v = h () w := by
    intro v w
    have hvw : Function.update v () (w ()) = w := by
      funext j
      cases j
      simp
    rw [← hh () v (w ()), hvw]
  let v₀ : Unit → Bool → ℝ := fun _ _ => 0
  let v₁ : Unit → Bool → ℝ := fun _ a => if a = false then 1 else 0
  have h₀ : charge v₀ () = 0 := by simp [charge, rule, v₀]
  have h₁ : charge v₁ () = 1 / 4 := by simp [charge, rule, v₁]
  rw [hc, hconst v₁ v₀, ← hc, h₀] at h₁
  norm_num at h₁

-- The example on a disconnected domain, for two agents.
example : ∃ D : Set (Bool → ℝ), ¬ IsPreconnected D ∧
    ∃ (f : (Fin 2 → D) → Bool) (p : (Fin 2 → D) → Fin 2 → ℝ),
      (∀ (b : Fin 2 → D) (a : Bool), ∑ i, (b i : Bool → ℝ) a ≤ ∑ i, (b i : Bool → ℝ) (f b)) ∧
      IsDominantStrategyIncentiveCompatible (Θ := fun _ => D)
        (Taxation.quasilinearUtility fun _ (x : D) => (x : Bool → ℝ)) (fun b => (f b, p b)) ∧
      ¬ ∃ h : Fin 2 → (Fin 2 → D) → ℝ, (∀ i b w, h i (Function.update b i w) = h i b) ∧
        ∀ b i, p b i = h i b - ∑ j ∈ univ.erase i, (b j : Bool → ℝ) (f b) :=
  exists_not_isPreconnected_not_groves

end MathlibExtTest.GameTheory.MechanismDesign.GrovesUniqueness
