/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SupportComponentCommonEntropy
import Mathlib.Tactic.NormNum

open InformationTheory Finset
open scoped ENNReal

-- A pair of independent fair bits has four positive atoms of mass one quarter. No pair
-- of decoders can produce positive left entropy with disagreement strictly below 1/4.
example (m : ℕ) (f g : Bool → Fin m) :
    let p := PMF.uniformFintype (Bool × Bool)
    (∑ z : Bool × Bool, if f z.1 = g z.2 then 0 else p z) < (1/4:ℝ≥0∞) →
      shannonEntropy ((p.map Prod.fst).map f) = 0 := by
  classical
  intro p err
  have uniform (z : Bool × Bool) : p z=(1/4:ℝ≥0∞) := by
    norm_num [p,PMF.uniformFintype_apply]
  have pos (z : Bool × Bool) : p z ≠ 0 := by rw [uniform];norm_num
  have h := support_component_common_entropy p (fun y => ⟨false,pos (false,y)⟩) (1/4)
    (by norm_num) (fun z _ => (uniform z).ge)
  have le := h.2.2.1.2 ⟨m,f,g,err,rfl⟩
  rw [h.2.2.2 pos] at le
  exact le_antisymm le (shannonEntropy_nonneg _)

-- Positive attainment. Mass `1/8` on `(0,0), (1,0), (1,1), (2,1)` and `1/2` on `(3,2)`; the left
-- letter `4` is unused. The chain joins `0` to `2`, which share no right neighbour, and the
-- optimum with disagreement below `1/8` is at least one bit.
noncomputable def chainMass (z : Fin 5 × Fin 3) : ℝ≥0∞ :=
  if z = (0, 0) ∨ z = (1, 0) ∨ z = (1, 1) ∨ z = (2, 1) then 1/8 else if z = (3, 2) then 1/2 else 0

noncomputable def chainLaw : PMF (Fin 5 × Fin 3) :=
  PMF.ofFintype chainMass (by
    simp [chainMass, Fintype.sum_prod_type, Fin.sum_univ_succ]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.add_eq_top]),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top]) (by simp [ENNReal.add_eq_top]),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num)

example :
    let rel := fun x x' : Fin 5 => ∃ y, chainLaw (x, y) ≠ 0 ∧ chainLaw (x', y) ≠ 0
    Quot.mk rel 0 = Quot.mk rel 2 ∧ ∃ H : ℝ, 1 ≤ H ∧ IsGreatest {z : ℝ | ∃ (m : ℕ)
      (f : Fin 5 → Fin m) (g : Fin 3 → Fin m),
      (∑ xy : Fin 5 × Fin 3, if f xy.1 = g xy.2 then 0 else chainLaw xy) < 1/8 ∧
        shannonEntropy ((chainLaw.map Prod.fst).map f) = z} H := by
  intro rel
  have val (z : Fin 5 × Fin 3) : chainLaw z = chainMass z := rfl
  obtain ⟨hit, -, great, -⟩ := support_component_common_entropy chainLaw
    (fun y => by
      fin_cases y
      exacts [⟨0, by simp [val, chainMass]⟩, ⟨1, by simp [val, chainMass]⟩,
        ⟨3, by simp [val, chainMass]⟩])
    (1/8) (by norm_num) (fun z hz => by
      fin_cases z <;> simp_all [chainMass]
      norm_num)
  have pos (x : Fin 5) (y : Fin 3) (h : chainMass (x, y) ≠ 0) : chainLaw (x, y) ≠ 0 := h
  refine ⟨((hit 0 0 (pos 0 0 (by simp [chainMass]))).trans
    (hit 1 0 (pos 1 0 (by simp [chainMass]))).symm).trans
    ((hit 1 1 (pos 1 1 (by simp [chainMass]))).trans
    (hit 2 1 (pos 2 1 (by simp [chainMass]))).symm), _, ?_, great⟩
  let f : Fin 5 → Fin 2 := fun x => if x = 3 then 1 else 0
  let g : Fin 3 → Fin 2 := fun y => if y = 2 then 1 else 0
  have err : (∑ xy : Fin 5 × Fin 3, if f xy.1 = g xy.2 then 0 else chainLaw xy) < 1/8 := by
    rw [Finset.sum_eq_zero fun z _ => by fin_cases z <;> simp [f, g, val, chainMass]]
    norm_num
  have marg (b : Fin 2) : ((chainLaw.map Prod.fst).map f b).toReal ≤ 1/2 := by
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    fin_cases b <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ, f, val, chainMass]
    rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.add_eq_top]),
      ENNReal.toReal_add (by simp [ENNReal.add_eq_top]) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have one : 1 ≤ shannonEntropy ((chainLaw.map Prod.fst).map f) := by
    have := negLogb_le_shannonEntropy _ marg
    rwa [show Real.logb 2 (1/2) = -1 by simp [Real.logb_inv], neg_neg] at this
  exact one.trans (great.2 ⟨2, f, g, err, rfl⟩)

-- Strict threshold. Mass `1/3` on `(0,0), (0,1), (1,1)`: every positive atom has mass `1/3`, so
-- with disagreement strictly below `1/3` the optimum is zero, while the identity labels disagree
-- with probability exactly `1/3` and have positive left entropy.
noncomputable def thirdMass (z : Fin 2 × Fin 2) : ℝ≥0∞ :=
  if z = (1, 0) then 0 else 1/3

noncomputable def thirdLaw : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype thirdMass (by
    simp [thirdMass, Fintype.sum_prod_type, Fin.sum_univ_succ]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num)

example (m : ℕ) (f g : Fin 2 → Fin m)
    (err : (∑ z : Fin 2 × Fin 2, if f z.1 = g z.2 then 0 else thirdLaw z) < 1/3) :
    shannonEntropy ((thirdLaw.map Prod.fst).map f) = 0 := by
  have val (z : Fin 2 × Fin 2) : thirdLaw z = thirdMass z := rfl
  have h := support_component_common_entropy thirdLaw
    (fun y => ⟨0, by fin_cases y <;> simp [val, thirdMass]⟩) (1/3) (by norm_num)
    (fun z hz => by fin_cases z <;> simp_all [thirdMass])
  obtain ⟨hit, -, ⟨-, up⟩, -⟩ := h
  have le := up ⟨m, f, g, err, rfl⟩
  have pos (x y : Fin 2) (hxy : (x, y) ≠ (1, 0)) : thirdLaw (x, y) ≠ 0 := by
    simp [val, thirdMass, hxy]
  have const : Quot.mk _ = Function.const (Fin 2) (Quot.mk _ 0) := funext fun x => by
    fin_cases x
    · rfl
    · exact (hit 1 1 (pos 1 1 (by decide))).trans (hit 0 1 (pos 0 1 (by decide))).symm
  rw [const] at le
  exact le_antisymm (le.trans_eq (@shannonEntropy_map_const _ _ (Fintype.ofFinite _) _ _))
    (shannonEntropy_nonneg _)

example : (∑ z : Fin 2 × Fin 2, if id z.1 = id z.2 then 0 else thirdLaw z) = 1/3 ∧
    0 < shannonEntropy ((thirdLaw.map Prod.fst).map id) := by
  have val (z : Fin 2 × Fin 2) : thirdLaw z = thirdMass z := rfl
  refine ⟨by simp [Fintype.sum_prod_type, Fin.sum_univ_succ, val, thirdMass], ?_⟩
  have marg (x : Fin 2) : ((thirdLaw.map Prod.fst).map id x).toReal ≤ 2/3 := by
    rw [PMF.map_id, PMF.map_apply, tsum_fintype]
    fin_cases x <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ, val, thirdMass]
    · rw [ENNReal.toReal_add (by simp) (by simp)]; norm_num
    · norm_num
  have neg : Real.logb 2 (2/3) < 0 := Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  exact (neg_pos.mpr neg).trans_le (negLogb_le_shannonEntropy _ marg)
