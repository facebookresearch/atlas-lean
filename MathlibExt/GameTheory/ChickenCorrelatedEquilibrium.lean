/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.MixedNashSupport

/-! # A correlated equilibrium of Chicken outside the Nash hull

We use the payoff table and correlated distribution of Hart, *Adaptive Heuristics*
(2005), §6, Figure 3, already available as `chickenCost` (negated payoffs) and `chickenCE`.
Hart and Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
(2000), §2, note that a Chicken correlated equilibrium can lie outside the convex hull
of Nash equilibrium distributions.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CorrelatedEquilibrium

open Convexity (StdSimplex)
open MathlibExt.GameTheory.MixedNashExistence (IsMixedNash isMixedNash_iff_support)

private theorem sum_fin_two_pi (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ s, f s = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  rw [← add_assoc]
  rfl

/-- The probabilities of staying determine the three Nash equilibria of Chicken. -/
private theorem isMixedNash_chicken_iff (σ : Fin 2 → StdSimplex ℝ (Fin 2)) :
    IsMixedNash (fun i s => -chickenCost i s) σ ↔
      ((σ 0).weights 1 = 0 ∧ (σ 1).weights 1 = 1) ∨
      ((σ 0).weights 1 = 1 ∧ (σ 1).weights 1 = 0) ∨
      ((σ 0).weights 1 = 1 / 4 ∧ (σ 1).weights 1 = 1 / 4) := by
  rw [isMixedNash_iff_support]
  -- Against stay probability `q`, the payoff for staying minus leaving is `1 - 4 * q`.
  -- Use the two support inequalities for each player, including the pure endpoints.
  have hleave0 : (σ 0).weights 0 = 1 - (σ 0).weights 1 := by
    have htotal := (σ 0).total_of_fintype
    rw [Fin.sum_univ_two] at htotal
    linarith
  have hleave1 : (σ 1).weights 0 = 1 - (σ 1).weights 1 := by
    have htotal := (σ 1).total_of_fintype
    rw [Fin.sum_univ_two] at htotal
    linarith
  have U00 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
      (fun i s => -chickenCost i s) σ 0 0
      = 5 * (σ 1).weights 0 + 3 * (σ 1).weights 1 := by
    simp only [MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff, sum_fin_two_pi]
    simp [Fin.prod_univ_two, Function.update, StdSimplex.weights_single, chickenCost]
    ring
  have U01 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
      (fun i s => -chickenCost i s) σ 0 1 = 6 * (σ 1).weights 0 := by
    simp only [MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff, sum_fin_two_pi]
    simp [Fin.prod_univ_two, Function.update, StdSimplex.weights_single, chickenCost]
    ring
  have U10 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
      (fun i s => -chickenCost i s) σ 1 0
      = 5 * (σ 0).weights 0 + 3 * (σ 0).weights 1 := by
    simp only [MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff, sum_fin_two_pi]
    simp [Fin.prod_univ_two, Function.update, StdSimplex.weights_single, chickenCost]
    ring
  have U11 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
      (fun i s => -chickenCost i s) σ 1 1 = 6 * (σ 0).weights 0 := by
    simp only [MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff, sum_fin_two_pi]
    simp [Fin.prod_univ_two, Function.update, StdSimplex.weights_single, chickenCost]
    ring
  have Udiff0 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
        (fun i s => -chickenCost i s) σ 0 1 -
        MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
        (fun i s => -chickenCost i s) σ 0 0
      = 1 - 4 * (σ 1).weights 1 := by
    rw [hleave1] at U00 U01
    linarith
  have Udiff1 : MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
        (fun i s => -chickenCost i s) σ 1 1 -
        MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff
        (fun i s => -chickenCost i s) σ 1 0
      = 1 - 4 * (σ 0).weights 1 := by
    rw [hleave0] at U10 U11
    linarith
  clear U00 U01 U10 U11
  constructor
  · intro h
    by_cases hp0 : (σ 0).weights 1 = 0
    · by_cases hq1 : (σ 1).weights 1 = 1
      · exact Or.inl ⟨hp0, hq1⟩
      · have hsupp1 : (σ 1).weights 0 ≠ 0 := by
          rw [hleave1]
          intro hc
          apply hq1
          linarith
        have h10 := h 1 0 hsupp1 1
        have hcontra : (1 : ℝ) ≤ 0 := by linarith [Udiff1, h10, hp0]
        norm_num at hcontra
    · by_cases hp1 : (σ 0).weights 1 = 1
      · by_cases hq0 : (σ 1).weights 1 = 0
        · exact Or.inr (Or.inl ⟨hp1, hq0⟩)
        · have h11 := h 1 1 hq0 0
          have hcontra : (1 : ℝ) ≤ 0 := by linarith [Udiff1, h11, hp1]
          norm_num at hcontra
      · have hsupp0 : (σ 0).weights 0 ≠ 0 := by
          rw [hleave0]
          intro hc
          apply hp1
          linarith
        have h01 := h 0 0 hsupp0 1
        have h00 := h 0 1 hp0 0
        have hq : (σ 1).weights 1 = 1 / 4 := by linarith [Udiff0, h01, h00]
        have hq0 : (σ 1).weights 1 ≠ 0 := by rw [hq]; norm_num
        have hq1' : (σ 1).weights 1 ≠ 1 := by rw [hq]; norm_num
        have hsupp1 : (σ 1).weights 0 ≠ 0 := by
          rw [hleave1]
          intro hc
          apply hq1'
          linarith
        have h10 := h 1 0 hsupp1 1
        have h11 := h 1 1 hq0 0
        have hp : (σ 0).weights 1 = 1 / 4 := by linarith [Udiff1, h10, h11]
        exact Or.inr (Or.inr ⟨hp, hq⟩)
  · rintro (⟨hp0, hq1⟩ | ⟨hp1, hq0⟩ | ⟨hp, hq⟩)
    · intro i a ha b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all <;> linarith [Udiff0, Udiff1]
    · intro i a ha b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all <;> linarith [Udiff0, Udiff1]
    · intro i a ha b
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all <;> linarith [Udiff0, Udiff1]

/-- The linear score `p(leave, leave) - 9 * p(stay, stay)`. -/
private def chickenHullScore : ((Fin 2 → Fin 2) → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p ![0, 0] - 9 * p ![1, 1]
  map_add' p q := by
    simp
    ring
  map_smul' r p := by
    simp
    ring

/-- Hart's Chicken distribution is a correlated equilibrium and is strictly separated from
all Nash equilibrium outcome distributions by a linear functional. This declaration proves
the separation certificate; it does not state the resulting convex-hull nonmembership. -/
theorem chickenCE_separates_mixedNash :
    IsCorrelatedEq chickenCost chickenCE 0 ∧
      ∃ L : ((Fin 2 → Fin 2) → ℝ) →ₗ[ℝ] ℝ, 0 < L chickenCE ∧
        ∀ σ : Fin 2 → StdSimplex ℝ (Fin 2), IsMixedNash (fun i s => -chickenCost i s) σ →
          L (productDist fun i => (σ i).weights) = 0 := by
  refine ⟨chickenCE_isCorrelatedEq, chickenHullScore, ?_, ?_⟩
  · change 0 < chickenCE ![0, 0] - 9 * chickenCE ![1, 1]
    norm_num [chickenCE]
  · intro σ hnash
    have hleave (i : Fin 2) : (σ i).weights 0 = 1 - (σ i).weights 1 := by
      have htotal := (σ i).total_of_fintype
      rw [Fin.sum_univ_two] at htotal
      linarith
    change productDist (fun i => (σ i).weights) ![0, 0] -
      9 * productDist (fun i => (σ i).weights) ![1, 1] = 0
    rcases (isMixedNash_chicken_iff σ).mp hnash with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
      norm_num [productDist, Fin.prod_univ_two, hleave, h₀, h₁]

end MathlibExt.GameTheory.CorrelatedEquilibrium
