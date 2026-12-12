/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RotationMapExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the absolute spectral expansion

Two connected regular multigraphs on two vertices have mean-zero eigenvalues `1 / 3`
and `-1 / 3`. The tests use attainment to determine their spectral expansions and the
upper-bound conclusion to bound a concrete negative eigenvalue. A three-vertex graph
with mean-zero eigenvalues `3 / 4` and `1 / 4` tests maximality and a strict bound.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
Bull. Amer. Math. Soc. 43 (2006), Section 2.
-/

open scoped BigOperators
open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.GraphTheory.RotationMapExpansion

private def positivePair : RotationMap Bool (Fin 3) where
  rot p := (if p.2 = 0 then !p.1 else p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h : p.2 = 0 <;> simp [h]

private def negativePair : RotationMap Bool (Fin 3) where
  rot p := (if p.2 = 0 then p.1 else !p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h : p.2 = 0 <;> simp [h]

private theorem positive_walk (f : Bool → ℝ) (hm : (𝔼 v, f v) = 0) :
    positivePair.normalizedWalk f = (1 / 3 : ℝ) • f := by
  have h : f true + f false = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    simpa [Fintype.sum_bool] using
      (div_eq_zero_iff.mp hm).resolve_right (by norm_num)
  funext v
  cases v <;> norm_num [normalizedWalk, positivePair, Fin.sum_univ_succ] <;> linarith

private theorem negative_walk (f : Bool → ℝ) (hm : (𝔼 v, f v) = 0) :
    negativePair.normalizedWalk f = (-1 / 3 : ℝ) • f := by
  have h : f true + f false = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    simpa [Fintype.sum_bool] using
      (div_eq_zero_iff.mp hm).resolve_right (by norm_num)
  funext v
  cases v <;> norm_num [normalizedWalk, negativePair, Fin.sum_univ_succ] <;> linarith

private theorem expansion_of_scalar_walk (G : RotationMap Bool (Fin 3)) (c : ℝ)
    (hw : ∀ f : Bool → ℝ, (𝔼 v, f v) = 0 → G.normalizedWalk f = c • f) :
    G.walkLambda = |c| := by
  obtain ⟨t, f, hfn, hfm, hfe, ha⟩ :=
    (G.walkLambda_isGreatest_abs_eigenvalue (by decide)).1
  have htf : t • f = c • f := hfe.symm.trans (hw f hfm)
  have ht : t = c := (smul_left_injective ℝ hfn) htf
  simpa only [ht] using ha

example : positivePair.walkLambda = (1 / 3 : ℝ) := by
  simpa using expansion_of_scalar_walk positivePair (1 / 3) positive_walk

example : negativePair.walkLambda = (1 / 3 : ℝ) := by
  convert expansion_of_scalar_walk negativePair (-1 / 3) negative_walk using 1
  norm_num

private def signFunction (v : Bool) : ℝ := if v then -1 else 1

example : (1 / 3 : ℝ) ≤ negativePair.walkLambda := by
  have hn : signFunction ≠ 0 := by
    intro h
    have h' := congrFun h false
    simp [signFunction] at h'
  have hm : (𝔼 v, signFunction v) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    norm_num [Fintype.sum_bool, signFunction]
  have h := (negativePair.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(-1 / 3 : ℝ), signFunction, hn, hm, negative_walk signFunction hm, rfl⟩
  norm_num at h
  exact h

private def lazyPath : RotationMap (Fin 3) (Fin 4) where
  rot p := (if p.2 = 0 then Equiv.swap 0 1 p.1 else
    if p.2 = 1 then Equiv.swap 1 2 p.1 else p.1, p.2)
  rot_rot p := by
    apply Prod.ext <;> by_cases h₀ : p.2 = 0 <;> by_cases h₁ : p.2 = 1 <;>
      simp [h₀, h₁]

private def largeFunction (v : Fin 3) : ℝ := if v = 0 then 1 else if v = 1 then 0 else -1

private def smallFunction (v : Fin 3) : ℝ := if v = 1 then -2 else 1

private theorem large_eigenvalue :
    largeFunction ≠ 0 ∧ (𝔼 v, largeFunction v) = 0 ∧
      lazyPath.normalizedWalk largeFunction = (3 / 4 : ℝ) • largeFunction := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrFun h 0
    norm_num [largeFunction] at h'
  · rw [Fintype.expect_eq_sum_div_card]
    norm_num [largeFunction, Fin.sum_univ_succ]
  · funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, largeFunction, Fin.sum_univ_succ,
        Equiv.swap_apply_def]

private theorem small_eigenvalue :
    smallFunction ≠ 0 ∧ (𝔼 v, smallFunction v) = 0 ∧
      lazyPath.normalizedWalk smallFunction = (1 / 4 : ℝ) • smallFunction := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := congrFun h 0
    norm_num [smallFunction] at h'
  · rw [Fintype.expect_eq_sum_div_card]
    norm_num [smallFunction, Fin.sum_univ_succ]
  · funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, smallFunction, Fin.sum_univ_succ,
        Equiv.swap_apply_def]

private theorem lazyPath_bound : lazyPath.IsWalkBound (3 / 4) := by
  refine ⟨by norm_num, ?_⟩
  intro f hm
  have hs : f 0 + f 1 + f 2 = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hm
    norm_num [Fin.sum_univ_succ] at hm
    linarith
  have hw : lazyPath.normalizedWalk f = fun v =>
      if v = 0 then (3 * f 0 + f 1) / 4 else
      if v = 1 then (f 0 + 2 * f 1 + f 2) / 4 else (f 1 + 3 * f 2) / 4 := by
    funext v
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) v <;>
      norm_num [normalizedWalk, lazyPath, Fin.sum_univ_succ,
        Equiv.swap_apply_def] <;> linarith
  rw [hw, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_succ]
  have h₂ : f 2 = -(f 0 + f 1) := by linarith
  rw [h₂]
  nlinarith [sq_nonneg (f 1)]

private theorem lazyPath_expansion : lazyPath.walkLambda = (3 / 4 : ℝ) := by
  apply le_antisymm (lazyPath.walkLambda_le_of_bound lazyPath_bound)
  have h := (lazyPath.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(3 / 4 : ℝ), largeFunction, large_eigenvalue.1, large_eigenvalue.2.1,
      large_eigenvalue.2.2, rfl⟩
  convert h using 1
  norm_num

example : lazyPath.walkLambda = (3 / 4 : ℝ) := lazyPath_expansion

example : |(1 / 4 : ℝ)| ≤ lazyPath.walkLambda ∧ |(1 / 4 : ℝ)| < lazyPath.walkLambda := by
  refine ⟨(lazyPath.walkLambda_isGreatest_abs_eigenvalue (by decide)).2
    ⟨(1 / 4 : ℝ), smallFunction, small_eigenvalue.1, small_eigenvalue.2.1,
      small_eigenvalue.2.2, rfl⟩, ?_⟩
  rw [lazyPath_expansion]
  norm_num

end MathlibExtTest.GraphTheory.RotationMapExpansion
