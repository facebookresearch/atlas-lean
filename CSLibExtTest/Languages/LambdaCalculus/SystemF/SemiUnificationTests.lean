/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.SystemF.SemiUnification

/-! # Tests for two-inequality semi-unification -/

namespace CSLibExtTest.Languages.LambdaCalculus.SystemF

open Cslib.Unification Cslib.Unification.Term

local notation "x₀" => (var 0 : Term Empty)
local notation "x₁" => (var 1 : Term Empty)

-- Dudenhefner, § IV, Example 33: map x₁ to x₀ → x₀ in both pairs. The first match
-- then sends x₀ to (x₀ → x₀) → (x₀ → x₀), and the second match is the identity.
private theorem example33_equations :
    let φ : ℕ → Term Empty := fun n ↦ if n = 1 then node x₀ x₀ else var n
    let ψ₁ := Subst.single 0 (node (node x₀ x₀) (node x₀ x₀))
    (subst φ x₀).subst ψ₁ = (node x₁ x₁).subst φ ∧
      ((node x₀ x₀).subst φ).subst var = subst φ x₁ := by
  simp only [subst_var, subst_node, Nat.zero_ne_one, ↓reduceIte, Subst.single_self, and_self]

example : TwoInequalitySemiUnifiable x₀ (node x₁ x₁) (node x₀ x₀) x₁ :=
  twoInequalitySemiUnifiable_iff.mpr
    ⟨_, ⟨_, example33_equations.1⟩, ⟨var, example33_equations.2⟩⟩

-- For the common left side x₀, the matches give the two outputs x₀ and x₀ → x₀.
private theorem left_uniform_equations :
    (subst var x₀).subst var = subst var x₀ ∧
      (subst var x₀).subst (Subst.single 0 (node x₀ x₀)) = (node x₀ x₀).subst var := by
  simp only [subst_id, subst_var, Subst.single_self, and_self]

example : TwoInequalitySemiUnifiable x₀ x₀ x₀ (node x₀ x₀) :=
  twoInequalitySemiUnifiable_iff.mpr
    ⟨var, ⟨var, left_uniform_equations.1⟩, ⟨_, left_uniform_equations.2⟩⟩

-- Count the arrows encountered by following only left children.
private def leftDepth : Term Empty → ℕ
  | .node l _ => leftDepth l + 1
  | _ => 0

private theorem leftDepth_le_subst (t : Term Empty) (ψ : ℕ → Term Empty) :
    leftDepth t ≤ leftDepth (t.subst ψ) := by
  induction t with
  | var => exact Nat.zero_le _
  | const c => exact c.elim
  | node l r ih _ =>
    rw [subst_node]
    exact Nat.succ_le_succ ih

private theorem grows_on_left (φ ψ : ℕ → Term Empty) (i j : ℕ)
    (h : ((node (var i) (var i)).subst φ).subst ψ = (var j).subst φ) :
    leftDepth (φ i) < leftDepth (φ j) := by
  have hd := congrArg leftDepth h
  simp only [subst_node, subst_var, leftDepth] at hd
  rw [← hd]
  exact Nat.lt_succ_of_le (leftDepth_le_subst (φ i) ψ)

-- Reversing the growing inequality makes it impossible, in either slot.
example : ¬ TwoInequalitySemiUnifiable (node x₀ x₀) x₀ x₀ x₀ := by
  intro h
  obtain ⟨φ, ⟨ψ, heq⟩, _⟩ := twoInequalitySemiUnifiable_iff.mp h
  exact Nat.lt_irrefl _ (grows_on_left φ ψ 0 0 heq)

example : ¬ TwoInequalitySemiUnifiable x₀ x₀ (node x₀ x₀) x₀ := by
  intro h
  obtain ⟨φ, _, ⟨ψ, heq⟩⟩ := twoInequalitySemiUnifiable_iff.mp h
  exact Nat.lt_irrefl _ (grows_on_left φ ψ 0 0 heq)

-- The left-uniform example cannot use a single matching substitution for both pairs.
example (φ ψ : ℕ → Term Empty) (h₁ : (subst φ x₀).subst ψ = subst φ x₀)
    (h₂ : (subst φ x₀).subst ψ = (node x₀ x₀).subst φ) : False := by
  rw [h₁] at h₂
  exact Nat.lt_irrefl _ (grows_on_left φ var 0 0 (by rw [subst_id]; exact h₂.symm))

-- Each pair can be solved on its own by sending its right-hand variable to the arrow on
-- its left. With a shared substitution, they force opposite strict depth inequalities.
example : ¬ TwoInequalitySemiUnifiable (node x₀ x₀) x₁ (node x₁ x₁) x₀ := by
  intro h
  obtain ⟨φ, ⟨ψ₁, h₁⟩, ⟨ψ₂, h₂⟩⟩ := twoInequalitySemiUnifiable_iff.mp h
  exact Nat.lt_asymm (grows_on_left φ ψ₁ 0 1 h₁) (grows_on_left φ ψ₂ 1 0 h₂)

end CSLibExtTest.Languages.LambdaCalculus.SystemF
