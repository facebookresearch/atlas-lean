/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.EvolutionFlow
public import Mathlib.Order.Interval.Set.Basic

/-!
# dL evolution-flow tests

Tests of `Cslib.DL.IsEvolutionFlow` over one variable: the path `x(u) = u` is a flow of
`x' = 1` from `0` to `1` in the full domain and is not one when the domain excludes the final
state; the path `x(u) = min(u, 0)` is a flow of `x' = 0` of duration `1` even though it has no
two-sided derivative at `0`, since only the restriction to `[0, 1]` matters; a wrong right-hand
side is rejected; and a flow of duration zero exists from a state in the domain to itself.
-/

@[expose] public section

namespace CSLibExtTest.Logics.DL.EvolutionFlow

open Cslib.DL

/-- The state with value `a` for the only variable. -/
def at₁ (a : ℝ) : State Unit := fun _ => a

/-- `x' = 1` for the only variable. -/
def sysOne : List (Unit × Term Unit) := [((), .const 1)]

/-- `x' = 0` for the only variable. -/
def sysZero : List (Unit × Term Unit) := [((), .const 0)]

-- `x(u) = u` solves `x' = 1` from 0 to 1 in the full domain.
example : IsEvolutionFlow sysOne Set.univ (at₁ 0) (at₁ 1) 1 (fun u => at₁ u) := by
  refine ⟨zero_le_one, rfl, rfl, fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro y hy
    exact absurd (by simp [sysOne]) hy
  · intro x e hxe t₀ _
    simp only [sysOne, List.mem_singleton, Prod.mk.injEq] at hxe
    obtain ⟨-, rfl⟩ := hxe
    have h : HasDerivWithinAt (fun tm : ℝ => tm) 1 (Set.Icc (0 : ℝ) 1) t₀ :=
      (hasDerivAt_id t₀).hasDerivWithinAt
    simpa [at₁, Term.eval] using h

-- The same path is not a flow when the domain `x ≤ 1/2` excludes its final state.
example : ¬ IsEvolutionFlow sysOne {s | s () ≤ 1 / 2} (at₁ 0) (at₁ 1) 1 (fun u => at₁ u) := by
  rintro ⟨-, -, -, hQ, -, -⟩
  have h := hQ 1 ⟨zero_le_one, le_rfl⟩
  norm_num [at₁] at h

-- `x(u) = min(u, 0)` has left derivative 1 and right derivative 0 at 0, but it is a flow of
-- `x' = 0` of duration 1: the equation is tested within `[0, 1]`, where the path is constant.
example : IsEvolutionFlow sysZero Set.univ (at₁ 0) (at₁ 0) 1 (fun u => at₁ (min u 0)) := by
  refine ⟨zero_le_one, by simp, by simp, fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro y hy
    exact absurd (by simp [sysZero]) hy
  · intro x e hxe t₀ ht₀
    simp only [sysZero, List.mem_singleton, Prod.mk.injEq] at hxe
    obtain ⟨-, rfl⟩ := hxe
    have h := (hasDerivWithinAt_const t₀ (Set.Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun u hu => min_eq_right hu.1) (min_eq_right ht₀.1)
    simpa [at₁, Term.eval] using h

-- A wrong right-hand side is rejected: `x(u) = u` is not a flow of `x' = 0`.
example : ¬ IsEvolutionFlow sysZero Set.univ (at₁ 0) (at₁ 1) 1 (fun u => at₁ u) := by
  rintro ⟨-, -, -, -, -, hode⟩
  have h₀ := hode () (.const 0) (by simp [sysZero]) 0 ⟨le_rfl, zero_le_one⟩
  have h₀' : HasDerivWithinAt (fun tm : ℝ => tm) 0 (Set.Icc (0 : ℝ) 1) 0 := by
    simpa [at₁, Term.eval] using h₀
  have h₁ : HasDerivWithinAt (fun tm : ℝ => tm) 1 (Set.Icc (0 : ℝ) 1) 0 :=
    (hasDerivAt_id 0).hasDerivWithinAt
  have h := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h₀' h₁
  norm_num at h

-- Duration zero: the constant path is a flow from a state in the domain to itself.
example : IsEvolutionFlow sysOne {s | s () ≤ 1 / 2} (at₁ 0) (at₁ 0) 0 (fun _ => at₁ 0) := by
  refine ⟨le_rfl, rfl, rfl, fun _ _ => by norm_num [at₁], fun _ _ _ _ => rfl, ?_⟩
  intro x e _ t₀ ht₀
  obtain rfl : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
  rw [Set.Icc_self]
  exact HasFDerivWithinAt.singleton

open MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted in
-- The real ODE semantics allows `x' = 1` from 0 to 1 when `x ≥ 0`,
-- but a domain `x = 0` forbids the same transition.
example :
    let ev := (differential_dynamic_logic_semantics (V := Unit)).val
    ProgRel ev (.ode sysOne (.ge (.var ()) (.const 0))) (at₁ 0) (at₁ 1) ∧
    ¬ ProgRel ev (.ode sysOne (.eq (.var ()) (.const 0))) (at₁ 0) (at₁ 1) := by
  let sem := differential_dynamic_logic_semantics (V := Unit)
  have hode := sem.property.2.1
  constructor
  · apply (hode sysOne (.ge (.var ()) (.const 0)) (at₁ 0) (at₁ 1)).2
    refine ⟨1, fun tm ↦ at₁ tm, zero_le_one, rfl, rfl, ?_, ?_, ?_⟩
    · intro tm htm
      change Sat sem.val (.ge (.var ()) (.const 0)) (at₁ tm)
      simpa [Sat, Term.eval, at₁] using htm.1
    · intro y hy
      exact absurd (by simp [sysOne]) hy
    · intro x e hxe t₀ _
      simp only [sysOne, List.mem_singleton, Prod.mk.injEq] at hxe
      obtain ⟨-, rfl⟩ := hxe
      have h : HasDerivWithinAt (fun tm : ℝ => tm) 1 (Set.Icc (0 : ℝ) 1) t₀ :=
        (hasDerivAt_id t₀).hasDerivWithinAt
      simpa [at₁, Term.eval] using h
  · intro h
    obtain ⟨r, φ, hr, _, ht, hQ, _, _⟩ :=
      (hode sysOne (.eq (.var ()) (.const 0)) (at₁ 0) (at₁ 1)).1 h
    have hend := hQ r ⟨hr, le_rfl⟩
    rw [ht] at hend
    change Sat sem.val (.eq (.var ()) (.const 0)) (at₁ 1) at hend
    norm_num [Sat, Term.eval, at₁] at hend

end CSLibExtTest.Logics.DL.EvolutionFlow
