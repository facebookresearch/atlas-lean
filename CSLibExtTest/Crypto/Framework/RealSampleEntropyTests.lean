/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.RealSampleEntropy
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

namespace Cslib.Crypto.Framework

open scoped BigOperators

-- This also checks that there need not be a finite ambient codomain.
example (x : Fin 4) : realSampleEntropy (fun i : Fin 4 ↦ (i : ℕ)) x = 0 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {x} (by simp [Fin.val_inj])]
  simp

example (x : Fin 4) : realSampleEntropy (fun _ : Fin 4 ↦ ()) x = 2 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ Finset.univ (by simp)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;> norm_num

private def obs (i : Fin 3) : Bool := i == 0

-- The three fibers, at inputs 0, 1, and 2, are respectively {0}, {1, 2}, and {1, 2}.
private theorem sample_zero : realSampleEntropy obs 0 = 0 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {0} (by decide)]
  simp

private theorem sample_one : realSampleEntropy obs 1 = 1 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {1, 2} (by decide)]
  norm_num [Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Real.logb_self_eq_one]

private theorem sample_two : realSampleEntropy obs 2 = 1 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {1, 2} (by decide)]
  norm_num [Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Real.logb_self_eq_one]

private theorem sample_mean : (∑ x, realSampleEntropy obs x) / Fintype.card (Fin 3) = 2 / 3 := by
  rw [Fin.sum_univ_three, sample_zero, sample_one, sample_two]
  norm_num

-- Compute ordinary Shannon entropy through the public cross-entropy API. This proof does not
-- reduce either entropy definition and does not use the real-sample-entropy identity.
private theorem entropy_sum {α : Type*} [Fintype α] (p : PMF α) (hp : ∀ a, p a ≠ 0) :
    InformationTheory.shannonEntropy p = ∑ a, (-(Real.logb 2 (p a).toReal)) * (p a).toReal := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have h := InformationTheory.crossEntropy_eq_shannonEntropy_add_klDiv p p
  rw [InformationTheory.klDiv_self, ENNReal.zero_div, add_zero,
    ← InformationTheory.lintegral_surprisal, MeasureTheory.lintegral_fintype] at h
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    InformationTheory.surprisal_of_ne_zero (hp _)] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (InformationTheory.shannonEntropy_nonneg _),
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top a))] at ht
  refine ht.symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  exact neg_nonneg.mpr (Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)))

private noncomputable def u : PMF (Fin 3) := PMF.uniformFintype _

private theorem uniform_mass (i : Fin 3) : (u i).toReal = (1 : ℝ) / 3 := by
  norm_num [u, PMF.uniformFintype_apply, ENNReal.toReal_inv]

private theorem observed_mass (b : Bool) : ((u.map obs) b).toReal =
    if b then (1 : ℝ) / 3 else 2 / 3 := by
  rw [PMF.toReal_map_apply_of_fintype]
  have ho (i : Fin 3) : obs i = false ↔ i ≠ 0 := by decide +revert
  have ht (i : Fin 3) : obs i = true ↔ i = 0 := by decide +revert
  cases b <;> norm_num [Fin.sum_univ_three, uniform_mass, ho, ht]

-- Independent calculation: H(F(X), X) = H(X), and the first marginal has masses 1/3, 2/3.
-- The chain rule gives H(X | F(X)) by subtracting the two Shannon entropies.
private theorem conditional_two_thirds :
    letI : Fintype (Set.range obs) := Fintype.ofFinite _
    InformationTheory.finiteConditionalEntropy
      ((PMF.uniformFintype (Fin 3)).map fun x ↦ (Set.rangeFactorization obs x, x)) = 2 / 3 := by
  let : Fintype (Set.range obs) := Fintype.ofFinite _
  let g : Fin 3 → Set.range obs × Fin 3 := fun i ↦ (Set.rangeFactorization obs i, i)
  let p := u.map g
  change InformationTheory.finiteConditionalEntropy p = 2 / 3
  have hgraph : Function.Injective g := fun _ _ h ↦ congrArg Prod.snd h
  have hmap : (p.map Prod.fst).map Subtype.val = u.map obs := by rw [PMF.map_comp, PMF.map_comp]; rfl
  have hobs := InformationTheory.shannonEntropy_map_of_injective (p.map Prod.fst)
    Subtype.val Subtype.val_injective
  rw [hmap] at hobs
  have hc := InformationTheory.shannonEntropy_eq_add_finiteConditionalEntropy p
  rw [InformationTheory.shannonEntropy_map_of_injective _ g hgraph, ← hobs] at hc
  have hu : ∀ a, u a ≠ 0 := fun a ha ↦ by have h := uniform_mass a; norm_num [ha] at h
  have hv : ∀ a, (u.map obs) a ≠ 0 := fun a ha ↦ by
    have h := observed_mass a
    cases a <;> norm_num [ha] at h
  rw [entropy_sum u hu, entropy_sum _ hv] at hc
  simp only [Fin.sum_univ_three, Fintype.sum_bool, uniform_mass, observed_mass,
    Bool.false_eq_true, ite_false, ite_true] at hc
  have hlog : Real.logb 2 ((2 : ℝ) / 3) = 1 + Real.logb 2 (1 / 3) := by
    rw [show (2 : ℝ) / 3 = 2 * (1 / 3) by ring,
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two]
  rw [hlog] at hc
  linarith

-- Compare the independently evaluated sides using the public identity.
example : (∑ x, realSampleEntropy obs x) / Fintype.card (Fin 3) = 2 / 3 := by
  rw [mean_realSampleEntropy_eq_conditionalEntropy]
  exact conditional_two_thirds

end Cslib.Crypto.Framework
