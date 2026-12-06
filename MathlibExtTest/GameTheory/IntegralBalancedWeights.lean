/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IntegralBalancedWeights
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ApproximateCore

-- Client: any balanced weights give a pair coalition weight at most one.
example (w : Finset (Fin 3) → ℝ) (hw : IsBalancedWeights w) : w {0, 1} ≤ 1 :=
  hw.le_one ⟨0, by simp⟩

-- Without the zero empty weight the bound fails at the empty coalition: these weights are
-- nonnegative and cover the only agent once, yet put weight `2` on `∅`.
private noncomputable def heavyEmpty (S : Finset (Fin 1)) : ℝ := if S = ∅ then 2 else 1

example : (∀ S, 0 ≤ heavyEmpty S) ∧
    (∀ j : Fin 1, ∑ S ∈ univ.filter (fun S => j ∈ S), heavyEmpty S = 1) ∧
    1 < heavyEmpty ∅ ∧ ¬ IsBalancedWeights heavyEmpty := by
  have hsets : ∀ j : Fin 1, univ.filter (fun S : Finset (Fin 1) => j ∈ S) = {univ} := by decide
  refine ⟨fun S => ?_, fun j => ?_, by norm_num [heavyEmpty], fun h => ?_⟩
  · unfold heavyEmpty
    split <;> norm_num
  · rw [hsets j, sum_singleton]
    simp [heavyEmpty]
  · have := h.empty
    norm_num [heavyEmpty] at this

-- Exercise: the weights `1` on `{0, 1}` and on `{0}` are not balanced, since agent `0` is covered
-- twice.
private noncomputable def overlapWeights (S : Finset (Fin 2)) : ℝ :=
  if S = {0} ∨ S = univ then 1 else 0

example : ¬ IsBalancedWeights overlapWeights := by
  intro h
  have hcover := h.coverage 0
  have hsets : univ.filter (fun S : Finset (Fin 2) => (0 : Fin 2) ∈ S) = {{0}, univ} := by decide
  have hne : ({0} : Finset (Fin 2)) ≠ univ := by decide
  rw [hsets, sum_pair hne] at hcover
  norm_num [overlapWeights] at hcover

-- The singleton partition gives integral balanced weights.
example : IsIntegralBalancedWeights
    (fun S : Finset (Fin 3) =>
      if S ∈ (⊥ : Finpartition (univ : Finset (Fin 3))).parts then 1 else 0) :=
  isIntegralBalancedWeights_iff_exists_finpartition.mpr ⟨⊥, fun _ => rfl⟩

-- The grand coalition alone gives integral balanced weights.
example : IsIntegralBalancedWeights
    (fun S : Finset (Fin 3) =>
      if S ∈ (Finpartition.indiscrete univ_nonempty.ne_empty).parts then 1 else 0) :=
  isIntegralBalancedWeights_iff_exists_finpartition.mpr ⟨_, fun _ => rfl⟩

-- Client: two overlapping coalitions cannot both have weight `1` in integral balanced weights.
example (w : Finset (Fin 3) → ℝ) (hw : IsIntegralBalancedWeights w) (h0 : w {0} = 1) :
    w {0, 1} = 0 := by
  obtain ⟨P, hP⟩ := isIntegralBalancedWeights_iff_exists_finpartition.mp hw
  rw [hP] at h0 ⊢
  have hmem : {0} ∈ P.parts := by
    by_contra h
    simp [h] at h0
  have hne : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have hnot : ({0, 1} : Finset (Fin 3)) ∉ P.parts := fun h =>
    hne (P.eq_of_mem_parts hmem h (mem_singleton_self 0) (by simp))
  simp [hnot]

-- Zero-one weights whose support is a partition are balanced, through the support form.
example (w : Finset (Fin 2) → ℝ) (h01 : ∀ S, w S = 0 ∨ w S = 1)
    (P : Finpartition (univ : Finset (Fin 2))) (hP : P.parts = univ.filter (fun S => w S = 1)) :
    IsBalancedWeights w :=
  (isBalancedWeights_iff_of_zero_or_one h01).mpr ⟨P, hP⟩

-- With no agents the only integral balanced weights are zero everywhere: the partition of the
-- empty set has no parts.
example (w : Finset (Fin 0) → ℝ) (hw : IsIntegralBalancedWeights w) (S : Finset (Fin 0)) :
    w S = 0 := by
  obtain ⟨P, hP⟩ := isIntegralBalancedWeights_iff_exists_finpartition.mp hw
  have hparts : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr (Subsingleton.elim _ _)
  simp [hP, hparts]
