/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
import Mathlib.Tactic.IntervalCases

open Cslib.Crypto.PublicKey.Lattice
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

-- For η = 1, the four ordered bit pairs give -1, 0, 0, 1. Thus each endpoint
-- has mass 1/4, zero has mass 1/2, and there is no mass elsewhere.
private lemma mass_one (z : ℤ) : centeredBinomial 1 z =
    if z = -1 then 1 / 4 else if z = 0 then 1 / 2 else if z = 1 then 1 / 4 else 0 := by
  have h := centeredBinomial_apply 1 z
  norm_num at h
  rw [h]
  by_cases hlo : z < -1
  · simp [show ¬(-1 ≤ z) by omega, show z ≠ -1 by omega, show z ≠ 0 by omega,
      show z ≠ 1 by omega]
  by_cases hhi : 1 < z
  · simp [show -1 ≤ z by omega, Nat.choose_eq_zero_of_lt (show 2 < (z + 1).toNat by omega),
      show z ≠ -1 by omega, show z ≠ 0 by omega, show z ≠ 1 by omega]
  have hl : -1 ≤ z := by omega
  have hh : z ≤ 1 := by omega
  interval_cases z <;> norm_num [Nat.choose, ← ENNReal.inv_pow, div_eq_mul_inv]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul] <;> simp

example : (-1 : ℤ) ∈ (centeredBinomial 1).support ∧ (1 : ℤ) ∈ (centeredBinomial 1).support ∧
    (-2 : ℤ) ∉ (centeredBinomial 1).support ∧ (2 : ℤ) ∉ (centeredBinomial 1).support := by
  norm_num [PMF.mem_support_iff, mass_one]

example : centeredBinomial 1 (-1) = centeredBinomial 1 1 := by
  norm_num [mass_one]

-- Client of the public identification with Mathlib's binomial law at the middle atom.
example : ((Bin(2, ⟨1 / 2, by norm_num⟩).toPMF).map (fun k : ℕ => (k : ℤ) - 1)) 0 = 1 / 2 :=
  (congrArg (fun p : PMF ℤ => p 0) (centeredBinomial_eq_map_binomial 1).symm).trans
    (by norm_num [mass_one])

private lemma measure_one : (centeredBinomial 1).toMeasure =
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ) := by
  apply Measure.ext_of_singleton
  intro z
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mass_one]
  by_cases hn : z = -1
  · subst z; simp
  by_cases hz : z = 0
  · subst z; simp
  by_cases hp : z = 1
  · subst z; simp
  · simp [hn, hz, hp, Ne.symm hn, Ne.symm hz, Ne.symm hp]

-- The three atom calculation has mean 0 and variance (1/4)·1 + (1/4)·1.
example : Var[(fun z : ℤ => (z : ℝ)); (centeredBinomial 1).toMeasure] = 1 / 2 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, measure_one]
  have integral_atoms (f : ℤ → ℝ) :
      ∫ z, f z ∂((1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℤ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℤ)) =
      f (-1) / 4 + f 0 / 2 + f 1 / 4 := by
    have atom (c : ℝ≥0∞) (hc : c ≠ ⊤) (x : ℤ) :
        Integrable f (c • Measure.dirac x) := (integrable_dirac (by simp)).smul_measure hc
    have hneg := atom (1 / 4) (by norm_num) (-1)
    have hzero := atom (1 / 2) (by norm_num) 0
    have hpos := atom (1 / 4) (by norm_num) 1
    rw [integral_add_measure (hneg.add_measure hzero) hpos, integral_add_measure hneg hzero]
    simp [integral_smul_measure, integral_dirac, div_eq_mul_inv, mul_comm]
  rw [integral_atoms (fun z : ℤ => (z : ℝ))]
  rw [integral_atoms]
  norm_num

private abbrev TwoBlocks := Fin 2 → Finset (Fin 1) × Finset (Fin 1)

private def reduceBlocks (b : TwoBlocks) (i : Fin 2) : ZMod 7 :=
  (↑((b i).1.card - ((b i).2.card : ℤ)) : ZMod 7)

private def target : Fin 2 → ZMod 7 := fun i => if i = 0 then -1 else 1

private def uniqueCoins : TwoBlocks := fun i =>
  if i = 0 then (∅, {0}) else ({0}, ∅)

-- One of the sixteen equally likely arrays produces (-1, 1).
private lemma joint_mass : (uniformOfFintype TwoBlocks).map reduceBlocks target = 1 / 16 := by
  have hfiber : ∀ b, target = reduceBlocks b ↔ b = uniqueCoins := by decide
  classical
  rw [PMF.map_apply, tsum_eq_single uniqueCoins]
  · rw [ite_eq_left ((hfiber _).2 rfl), uniformOfFintype_apply]
    norm_num [TwoBlocks, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, div_eq_mul_inv]
  · intro b hb
    exact ite_eq_right (fun h => hb ((hfiber _).1 h))

private lemma reduced_mass_endpoint (k : ℤ) (hk : k = -1 ∨ k = 1) :
    ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 7))) (k : ZMod 7) = 1 / 4 := by
  classical
  rw [PMF.map_apply, tsum_eq_single k]
  · rw [ite_eq_left rfl, mass_one]
    rcases hk with rfl | rfl <;> norm_num
  · intro z hz
    by_cases he : (k : ZMod 7) = (z : ZMod 7)
    · rw [ite_eq_left he, mass_one]
      rw [ZMod.intCast_eq_intCast_iff'] at he
      have hn : z ≠ -1 := by rcases hk with hk | hk <;> omega
      have h0 : z ≠ 0 := by rcases hk with hk | hk <;> omega
      have hp : z ≠ 1 := by rcases hk with hk | hk <;> omega
      simp [hn, h0, hp]
    · exact ite_eq_right he

-- Independently compute the two marginals from their three possible unreduced values.
example : (∏ i, ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 7))) (target i)) = 1 / 16 := by
  rw [Fin.prod_univ_two]
  change ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 7))) ((-1 : ℤ) : ZMod 7) *
    ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 7))) ((1 : ℤ) : ZMod 7) = 1 / 16
  rw [reduced_mass_endpoint (-1) (Or.inl rfl), reduced_mass_endpoint 1 (Or.inr rfl)]
  rw [one_div, one_div, ← ENNReal.mul_inv] <;> norm_num

-- Client of the public joint-mass factorization at the same coefficient vector.
example : (∏ i, ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 7))) (target i)) = 1 / 16 :=
  (centeredBinomial_coefficients_apply 1 7 target).symm.trans joint_mass

-- Modulo two, the two unequal bit pairs give residue 1 and the two equal pairs give
-- residue 0. Thus four of the sixteen arrays attain the vector (1, 0).
private def targetModTwo : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0

private def reduceModTwo (b : TwoBlocks) (i : Fin 2) : ZMod 2 :=
  (↑((b i).1.card - ((b i).2.card : ℤ)) : ZMod 2)

private lemma joint_mass_modTwo :
    (uniformOfFintype TwoBlocks).map reduceModTwo targetModTwo = 1 / 4 := by
  have hcard : ((Finset.univ : Finset TwoBlocks).filter
      (fun b => targetModTwo = reduceModTwo b)).card = 4 := by decide
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num [TwoBlocks, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, div_eq_mul_inv]
  rw [show (16 : ℝ≥0∞) = 4 * 4 by norm_num, ENNReal.mul_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul] <;> simp

private lemma mass_modTwo (r : ZMod 2) :
    ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 2))) r = 1 / 2 := by
  have hcases : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := {(-1 : ℤ), 0, 1})]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hneg, Int.cast_zero, Int.cast_one]
    rcases hcases r with rfl | rfl <;> norm_num [mass_one, div_eq_mul_inv]
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul] <;> simp
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    have hn : z ≠ -1 := fun h => hz (Or.inl h)
    have h0 : z ≠ 0 := fun h => hz (Or.inr (Or.inl h))
    have hp : z ≠ 1 := fun h => hz (Or.inr (Or.inr h))
    simp [mass_one, hn, h0, hp]

-- Check the reduced marginal product independently of the factorization theorem.
example : (∏ i, ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 2))) (targetModTwo i)) = 1 / 4 := by
  rw [Fin.prod_univ_two, mass_modTwo, mass_modTwo, one_div, one_div, ← ENNReal.mul_inv] <;> norm_num

-- The public factorization must also match the exact count with modular collisions.
example : (∏ i, ((centeredBinomial 1).map (fun z : ℤ => (z : ZMod 2))) (targetModTwo i)) = 1 / 4 :=
  (centeredBinomial_coefficients_apply 1 2 targetModTwo).symm.trans joint_mass_modTwo

-- Bool indexes two coefficients without reindexing, and modulus zero leaves the
-- integer samples unchanged: the point (-1, 0) has mass (1/4) · (1/2).
example :
    ((uniformOfFintype (Bool → Finset (Fin 1) × Finset (Fin 1))).map (fun b i =>
      (↑((b i).1.card - ((b i).2.card : ℤ)) : ZMod 0))) (fun i => if i then 0 else -1) = 1 / 8 := by
  refine (centeredBinomial_coefficients_apply 1 0 (fun i : Bool => if i then 0 else -1)).trans ?_
  change (∏ i : Bool, ((centeredBinomial 1).map (id : ℤ → ℤ)) (if i then 0 else -1)) = 1 / 8
  rw [PMF.map_id, Fintype.prod_bool]
  norm_num [mass_one, div_eq_mul_inv]
  rw [← ENNReal.mul_inv] <;> norm_num

-- With no coordinates, there is just one array and the empty product of masses is one.
example :
    ((uniformOfFintype (Empty → Finset (Fin 1) × Finset (Fin 1))).map (fun b i =>
      (↑((b i).1.card - ((b i).2.card : ℤ)) : ZMod 7))) (Empty.elim : Empty → ZMod 7) = 1 := by
  exact (centeredBinomial_coefficients_apply 1 7 (Empty.elim : Empty → ZMod 7)).trans (by simp)

-- The residue 6 has centered representative -1 modulo 7. At the even boundary q = 2,
-- the residue of -1 instead has representative +1, so the strict no-wrap hypothesis matters.
example : (6 : ZMod 7).valMinAbs = -1 := by decide
example : (-1 : ZMod 2).valMinAbs = 1 := by decide

example : ((-1 : ℤ) : ZMod 7).valMinAbs = -1 :=
  valMinAbs_intCast_of_mem_centeredBinomial_support (η := 1) (by decide)
    (by norm_num [PMF.mem_support_iff, mass_one])
