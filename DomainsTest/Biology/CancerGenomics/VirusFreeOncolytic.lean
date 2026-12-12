/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.VirusFreeOncolytic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the virus-free equilibria of the oncolytic virotherapy model

On the all-ones parameter set `testParams` (with delay `τ = 0`), the normal-only
state is an equilibrium by direct computation, while the tumour-only and coexistence
states are equilibria through the classification; the tumour coordinate is nonzero
for every admissible parameter set, hence positive on `testParams`; every nonzero
virus-free equilibrium has normal-cell count `0` or `KN`; a state with normal-cell
count `2` satisfies no classification case; and the zero state is a virus-free
equilibrium, so its exclusion from the classification is load-bearing. The tumour
coordinate on `testParams` is the explicit value `√2 / 2`. A second parameter set
`testParams2` with `gammaT ≠ rT` exercises the linear coefficient of the tumour
quadratic: there the tumour and immune coordinates are the explicit values `1 / 2`
and `1 / 3`, and the tumour-only state is an equilibrium by direct computation.

Sources: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
model Equations (1)–(7) and virus-free steady states (8)–(10),
https://doi.org/10.1371/journal.pone.0184347.
-/

open WantedExt.Biology.VirusFreeOncolyticWanted

namespace DomainsTest.Biology.VirusFreeOncolytic

/-- All-ones parameters with zero delay: every positivity hypothesis holds. -/
private def testParams : Parameters :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0⟩

private theorem testParams_adm : Admissible testParams := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;>
    norm_num [testParams]

/-- The tumour-only state on `testParams`. -/
private noncomputable def testET : State :=
  ⟨0, 0, tumourCellEquilibrium testParams, 0, 0,
    tumourImmuneEquilibrium testParams, 0⟩

/-- The coexistence state on `testParams`. -/
private noncomputable def testENT : State :=
  ⟨1, 0, tumourCellEquilibrium testParams, 0, 0,
    tumourImmuneEquilibrium testParams, 0⟩

/-- The normal-only state is an equilibrium on `testParams`, by direct computation. -/
private theorem testEN_direct :
    IsConstantEquilibrium testParams ⟨1, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [testParams]

/-- `√9 = 3`, by writing `9` as a square. -/
private theorem sqrt_nine : Real.sqrt 9 = 3 := by
  have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
  rw [h9]
  exact Real.sqrt_sq (by norm_num)

/-- `√8 = 2 * √2`, by splitting off the square factor `4`. -/
private theorem sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- On the all-ones parameters the tumour coordinate is `√2 / 2`. -/
private theorem testT0_value :
    tumourCellEquilibrium testParams = Real.sqrt 2 / 2 := by
  have hT : tumourCellEquilibrium testParams = Real.sqrt 8 / 4 := by
    simp only [tumourCellEquilibrium, testParams]
    norm_num
  rw [hT, sqrt_eight]
  ring

/-- Non-uniform parameters with zero delay: as `testParams` but with `gammaT = 2`, so
`gammaT ≠ rT` and the linear coefficient of the tumour quadratic is nonzero. -/
private def testParams2 : Parameters :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0⟩

private theorem testParams2_adm : Admissible testParams2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;>
    norm_num [testParams2]

/-- On `testParams2` the tumour killing rate differs from the growth rate, so the linear
coefficient of the tumour quadratic does not vanish (it equals `1`). -/
private theorem testParams2_gammaT_ne_rT : testParams2.gammaT ≠ testParams2.rT := by
  norm_num [testParams2]

/-- On `testParams2` the tumour coordinate is `1 / 2`: the discriminant is `9`. -/
private theorem test2T0_value : tumourCellEquilibrium testParams2 = 1 / 2 := by
  have hT : tumourCellEquilibrium testParams2 = (-1 + Real.sqrt 9) / 4 := by
    simp only [tumourCellEquilibrium, testParams2]
    norm_num
  rw [hT, sqrt_nine]
  norm_num

/-- On `testParams2` the immune coordinate is `1 / 3`. -/
private theorem test2Y0_value : tumourImmuneEquilibrium testParams2 = 1 / 3 := by
  simp only [tumourImmuneEquilibrium, test2T0_value]
  norm_num [testParams2]

/-- The tumour-only state on `testParams2` is an equilibrium by direct computation. -/
private theorem test2ET_direct : IsConstantEquilibrium testParams2
    ⟨0, 0, tumourCellEquilibrium testParams2, 0, 0,
      tumourImmuneEquilibrium testParams2, 0⟩ := by
  rw [test2T0_value, test2Y0_value]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [testParams2]

/-- The tumour coordinate is nonzero for every admissible parameter set: otherwise the
tumour-only state would be the zero state, contradicting its exclusion. -/
private theorem tumourCellEquilibrium_ne_zero (p : Parameters) (hp : Admissible p) :
    tumourCellEquilibrium p ≠ 0 := by
  intro hT0
  have hET := (isNonzeroVirusFreeEquilibrium_iff p
    ⟨0, 0, tumourCellEquilibrium p, 0, 0, tumourImmuneEquilibrium p, 0⟩
    hp).mpr (Or.inr (Or.inl rfl))
  have hne := hET.2.2.2.2.2
  apply hne
  have hY0 : tumourImmuneEquilibrium p = 0 := by
    simp only [tumourImmuneEquilibrium, hT0, mul_zero, zero_div]
  simp only [hT0, hY0, zeroState]

/-- Every nonzero virus-free equilibrium has normal-cell count `0` or `KN`. -/
private theorem ns_dichotomy (p : Parameters) (hp : Admissible p) (s : State)
    (hNS : 0 ≤ s.NS) (hTS : 0 ≤ s.TS) (hYT : 0 ≤ s.YT)
    (hvf : IsVirusFree s) (heq : IsConstantEquilibrium p s)
    (hne : s ≠ zeroState) : s.NS = 0 ∨ s.NS = p.KN := by
  have hdisj := (isNonzeroVirusFreeEquilibrium_iff p s hp).mp
    ⟨hNS, hTS, hYT, hvf, heq, hne⟩
  rcases hdisj with h | h | h
  · right
    rw [h]
  · left
    rw [h]
  · right
    rw [h]

/-- The tumour coordinate is positive (hence the instance non-degenerate) on `testParams`. -/
private theorem testT0_pos : 0 < tumourCellEquilibrium testParams := by
  have hET := (isNonzeroVirusFreeEquilibrium_iff testParams testET
    testParams_adm).mpr (Or.inr (Or.inl rfl))
  exact lt_of_le_of_ne' hET.2.1
    (tumourCellEquilibrium_ne_zero testParams testParams_adm)

/-- The immune coordinate is nonnegative on `testParams`. -/
private theorem testY0_nonneg : 0 ≤ tumourImmuneEquilibrium testParams := by
  have hET := (isNonzeroVirusFreeEquilibrium_iff testParams testET
    testParams_adm).mpr (Or.inr (Or.inl rfl))
  exact hET.2.2.1

/-- The tumour-only state is an equilibrium on `testParams`. -/
private theorem testET_eq : IsConstantEquilibrium testParams testET := by
  have hET := (isNonzeroVirusFreeEquilibrium_iff testParams testET
    testParams_adm).mpr (Or.inr (Or.inl rfl))
  exact hET.2.2.2.2.1

/-- The coexistence state is an equilibrium on `testParams`. -/
private theorem testENT_eq : IsConstantEquilibrium testParams testENT := by
  have hENT := (isNonzeroVirusFreeEquilibrium_iff testParams testENT
    testParams_adm).mpr (Or.inr (Or.inr rfl))
  exact hENT.2.2.2.2.1

/-- A state with normal-cell count `2` (neither `0` nor `KN = 1`) satisfies no case. -/
example : ¬(0 ≤ (2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
    IsVirusFree (⟨2, 0, 0, 0, 0, 0, 0⟩ : State) ∧
    IsConstantEquilibrium testParams ⟨2, 0, 0, 0, 0, 0, 0⟩ ∧
    (⟨2, 0, 0, 0, 0, 0, 0⟩ : State) ≠ zeroState) := by
  intro hLHS
  have hdisj := (isNonzeroVirusFreeEquilibrium_iff testParams
    ⟨2, 0, 0, 0, 0, 0, 0⟩ testParams_adm).mp hLHS
  rcases hdisj with h | h | h
  · exfalso
    have hNS := congrArg State.NS h
    simp only [testParams] at hNS
    norm_num at hNS
  · exfalso
    have hNS := congrArg State.NS h
    simp only [] at hNS
    norm_num at hNS
  · exfalso
    have hNS := congrArg State.NS h
    simp only [testParams] at hNS
    norm_num at hNS

/-- The zero state is virus-free and an equilibrium for any parameters, so its
exclusion from the classification is load-bearing. -/
private theorem zeroState_virusFree_equilibrium (p : Parameters) :
    IsVirusFree zeroState ∧ IsConstantEquilibrium p zeroState := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [zeroState, add_zero, zero_div, mul_zero, zero_mul, sub_zero]
  · simp only [zeroState, add_zero, zero_div, mul_zero, zero_mul, sub_zero]
  · simp only [zeroState, mul_zero, sub_zero]
  · simp only [zeroState, add_zero, zero_div, mul_zero, sub_zero]
  · simp only [zeroState, add_zero, mul_zero, sub_zero]
  · simp only [zeroState, add_zero, zero_div, mul_zero, sub_zero]
  · simp only [zeroState, add_zero, mul_zero, sub_zero]

end DomainsTest.Biology.VirusFreeOncolytic
