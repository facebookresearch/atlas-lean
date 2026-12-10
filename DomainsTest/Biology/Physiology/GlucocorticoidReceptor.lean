/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.GlucocorticoidReceptor
import Mathlib.Tactic.Linarith

/-!
# Tests for glucocorticoid receptor scaling

`DomainsTest.Biology.GlucocorticoidReceptor.parameters` has positive constants
and nonzero stress.
`DomainsTest.Biology.GlucocorticoidReceptor.dimensional_equilibrium` verifies
all four dimensional equations at positive concentrations.
`DomainsTest.Biology.GlucocorticoidReceptor.scaled_equilibrium` applies the scaling
theorem with nonidentity time and concentration scalings. The examples check the
three degradation ratios, positive scaled stress, and the three nonlinear
equilibrium equations.

## References

S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon,
"Inclusion of the glucocorticoid receptor in a hypothalamic pituitary adrenal axis
model reveals bistability", Theoretical Biology and Medical Modelling 4 (2007),
8, Model, Eqs. (5)–(8), quasi-equilibrium assumptions, scaled variables and
Eqs. (9)–(12), https://doi.org/10.1186/1742-4682-4-8.
-/

namespace DomainsTest.Biology.GlucocorticoidReceptor

open WantedExt.Biology.GlucocorticoidReceptorWanted

private def parameters : Parameters where
  K_c := 2
  K_a := 8
  K_o := 2
  K_r := 8
  K_cr := 1
  K_cd := 3
  K_ad := 4
  K_od := 2
  K_rd := 5
  K_i1 := 1
  K_i2 := 1
  K := 1
  F := 4
  production_pos := by norm_num
  degradation_pos := by norm_num
  inhibition_pos := by norm_num
  affinity_pos := by norm_num
  stress_nonneg := by norm_num

private theorem dimensional_equilibrium :
    IsDimensionalSolution parameters (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    norm_num
  all_goals
    intro T hT
    convert hasDerivAt_const T (1 : ℝ) using 1; norm_num [parameters]

private theorem scaled_equilibrium :
    ∃ q : ScaledParameters, q.k_cd = 3 / 2 ∧ q.k_ad = 2 ∧ q.k_rd = 5 / 2 ∧
      IsScaledSolution q (fun _ => 1) (fun _ => 1 / 4)
        (fun _ => 1 / 4) (fun _ => 1 / 4) := by
  obtain ⟨q, hcd, had, hrd, hq⟩ := exists_scaledParameters parameters
  norm_num [parameters] at hcd had hrd
  refine ⟨q, hcd, had, hrd, ?_⟩
  apply hq (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 4)
    dimensional_equilibrium
  intro T
  norm_num [parameters]

example :
    ∃ q : ScaledParameters, q.k_cd = 3 / 2 ∧ q.k_ad = 2 ∧ q.k_rd = 5 / 2 ∧
      IsScaledSolution q (fun _ => 1) (fun _ => 1 / 4)
        (fun _ => 1 / 4) (fun _ => 1 / 4) ∧
      0 < q.f := by
  obtain ⟨q, hcd, had, hrd, hs⟩ := scaled_equilibrium
  have hi : 0 < (1 / 4 : ℝ) / q.k_i1 := div_pos (by norm_num) q.inhibition_pos.1
  have hden : 0 < 1 + (1 / 4 : ℝ) / q.k_i1 := by linarith
  have hC := (hs.crh 0 (by norm_num)).unique (hasDerivAt_const 0 (1 : ℝ))
  simp only [hcd, mul_one] at hC
  have heq : (1 + q.f) / (1 + (1 / 4) / q.k_i1) = 3 / 2 := by linarith
  have hf := (div_eq_iff hden.ne').mp heq
  exact ⟨q, hcd, had, hrd, hs, by linarith⟩

example :
    ∃ q : ScaledParameters,
      (1 + q.f) / (1 + (1 / 4) / q.k_i1) = 3 / 2 ∧
      1 / (1 + (1 / 16) / q.k_i2) = 1 / 2 ∧
      (1 / 16) ^ 2 / (q.k + (1 / 16) ^ 2) + q.k_cr = 5 / 8 := by
  obtain ⟨q, hcd, had, hrd, hs⟩ := scaled_equilibrium
  have hC := (hs.crh 1 (by norm_num)).unique (hasDerivAt_const 1 (1 : ℝ))
  have hA := (hs.acth 1 (by norm_num)).unique (hasDerivAt_const 1 (1 / 4 : ℝ))
  have hR := (hs.receptor 1 (by norm_num)).unique (hasDerivAt_const 1 (1 / 4 : ℝ))
  norm_num [hcd, had, hrd] at hC hA hR
  refine ⟨q, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

end DomainsTest.Biology.GlucocorticoidReceptor
