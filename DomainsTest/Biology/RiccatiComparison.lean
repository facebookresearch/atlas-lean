/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.RiccatiComparison
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for Riccati comparison and exponential growth

The tests use damping `2`, coefficient `-8`, and comparison function `exp`.
They exercise comparison existence, universal comparison, and exponential growth
on `[1, 3)` and `[1, ∞)` with rate `1`.
-/

namespace DomainsTest.Biology.RiccatiComparison

open WantedExt.Biology.RiccatiComparisonWanted

private lemma exp_derivatives (I : Set ℝ) (hI : UniqueDiffOn ℝ I) :
    ∀ t ∈ I, derivWithin Real.exp I t = Real.exp t ∧
      derivWithin (derivWithin Real.exp I) I t = Real.exp t := by
  have hfirst : Set.EqOn (derivWithin Real.exp I) Real.exp I :=
    fun t ht => (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (hI t ht)
  intro t ht
  refine ⟨hfirst ht, ?_⟩
  rw [derivWithin_congr hfirst (hfirst ht)]
  exact hfirst ht

private lemma exercise (t₁ : WithTop ℝ) (ht₁ : (1 : WithTop ℝ) < t₁)
    (hI : UniqueDiffOn ℝ (timeInterval 1 t₁)) :
    let I := timeInterval 1 t₁
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn I (fun _ => 2) (fun _ => -8) Y ∧
      Y 1 = Real.exp 1 ∧ derivWithin Y I 1 = Real.exp 1 ∧
      ∀ t ∈ I, Real.exp t ≤ Y t) ∧
    (∀ Y : ℝ → ℝ, IsLinearODESolutionOn I (fun _ => 2) (fun _ => -8) Y →
      Y 1 = Real.exp 1 → derivWithin Y I 1 = Real.exp 1 →
      ∀ t ∈ I, Real.exp t ≤ Y t) ∧
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn I (fun _ => 2) (fun _ => -8) Y ∧
      ∀ t ∈ I, Real.exp (2 * t) ≤ Y t ∧ Real.exp t ≤ Y t / Real.exp t) := by
  dsimp only
  have hleft : (1 : ℝ) ∈ timeInterval 1 t₁ := ⟨le_rfl, ht₁⟩
  have hexp : ContDiffOn ℝ 2 Real.exp (timeInterval 1 t₁) :=
    Real.contDiff_exp.contDiffOn
  have hpos : ∀ t ∈ timeInterval 1 t₁, 0 < Real.exp t :=
    fun t _ => Real.exp_pos t
  have hbound : ∀ t ∈ timeInterval 1 t₁,
      (-8 : ℝ) ≤ -derivWithin (derivWithin Real.exp (timeInterval 1 t₁))
        (timeInterval 1 t₁) t / Real.exp t -
        (derivWithin Real.exp (timeInterval 1 t₁) t / Real.exp t) * 2 := by
    intro t ht
    obtain ⟨hd, hdd⟩ := exp_derivatives _ hI t ht
    rw [hd, hdd]
    norm_num [neg_div, (Real.exp_pos t).ne']
  obtain ⟨hcomp, hgrowth⟩ := riccati_comparison_and_exponential_growth
    1 t₁ (by norm_num) ht₁ (fun _ => 2) (fun _ => -8)
    continuousOn_const continuousOn_const
  obtain ⟨⟨Y, hY, hY₀, hY₁⟩, hcompY⟩ := hcomp Real.exp hexp hpos hbound
  have hdleft := (exp_derivatives _ hI 1 hleft).1
  refine ⟨⟨Y, hY, hY₀, hY₁.trans hdleft, fun t ht =>
    (hcompY Y hY hY₀ hY₁ t ht).1⟩, ?_, ?_⟩
  · intro Z hZ hZ₀ hZ₁ t ht
    exact (hcompY Z hZ hZ₀ (hZ₁.trans hdleft.symm) t ht).1
  · have hexpbound : ∀ t ∈ timeInterval 1 t₁,
        (-8 : ℝ) ≤ -derivWithin (derivWithin Real.exp (timeInterval 1 t₁))
          (timeInterval 1 t₁) t / Real.exp t -
          (derivWithin Real.exp (timeInterval 1 t₁) t / Real.exp t + 1) * 2 -
          2 * 1 * (derivWithin Real.exp (timeInterval 1 t₁) t / Real.exp t) - 1 ^ 2 := by
      intro t ht
      obtain ⟨hd, hdd⟩ := exp_derivatives _ hI t ht
      rw [hd, hdd]
      norm_num [neg_div, (Real.exp_pos t).ne']
    obtain ⟨Z, hZ, hZgrowth⟩ := hgrowth Real.exp 1 hexp hpos (by norm_num) hexpbound
    refine ⟨Z, hZ, fun t ht => ?_⟩
    simpa only [one_mul, ← Real.exp_add, ← two_mul] using hZgrowth t ht

example :
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 3)
      (fun _ => 2) (fun _ => -8) Y ∧ Y 1 = Real.exp 1 ∧
      derivWithin Y (timeInterval 1 3) 1 = Real.exp 1 ∧
      ∀ t ∈ timeInterval 1 3, Real.exp t ≤ Y t) ∧
    (∀ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 3)
      (fun _ => 2) (fun _ => -8) Y → Y 1 = Real.exp 1 →
      derivWithin Y (timeInterval 1 3) 1 = Real.exp 1 →
      ∀ t ∈ timeInterval 1 3, Real.exp t ≤ Y t) ∧
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 3)
      (fun _ => 2) (fun _ => -8) Y ∧
      ∀ t ∈ timeInterval 1 3, Real.exp (2 * t) ≤ Y t ∧
        Real.exp t ≤ Y t / Real.exp t) := by
  apply exercise 3 (by norm_num)
  convert uniqueDiffOn_Ico (1 : ℝ) 3 using 1
  ext t
  change (1 ≤ t ∧ (t : WithTop ℝ) < ((3 : ℝ) : WithTop ℝ)) ↔ (1 ≤ t ∧ t < 3)
  simp only [WithTop.coe_lt_coe]

example :
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 ⊤)
      (fun _ => 2) (fun _ => -8) Y ∧ Y 1 = Real.exp 1 ∧
      derivWithin Y (timeInterval 1 ⊤) 1 = Real.exp 1 ∧
      ∀ t ∈ timeInterval 1 ⊤, Real.exp t ≤ Y t) ∧
    (∀ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 ⊤)
      (fun _ => 2) (fun _ => -8) Y → Y 1 = Real.exp 1 →
      derivWithin Y (timeInterval 1 ⊤) 1 = Real.exp 1 →
      ∀ t ∈ timeInterval 1 ⊤, Real.exp t ≤ Y t) ∧
    (∃ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval 1 ⊤)
      (fun _ => 2) (fun _ => -8) Y ∧
      ∀ t ∈ timeInterval 1 ⊤, Real.exp (2 * t) ≤ Y t ∧
        Real.exp t ≤ Y t / Real.exp t) := by
  apply exercise ⊤ (by simp)
  convert uniqueDiffOn_Ici (1 : ℝ) using 1
  ext t
  simp [timeInterval]

end DomainsTest.Biology.RiccatiComparison
