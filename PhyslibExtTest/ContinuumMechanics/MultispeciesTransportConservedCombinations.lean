/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ContinuumMechanics.MultispeciesTransportConservedCombinations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests of conserved combinations on the unit cube

The examples use two reacting species with stoichiometric column `(-1, 1)` and unit reaction
rate. The first has nonzero outward flux and storage derivative `-1`. The second has evolving
species and opposite nonzero species fluxes, with constant weighted total.

## Declarations

- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.concentration`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.speciesFlux`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.model`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.weightedFlux`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.storage_changes`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.total_conserved`.
- `PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations.species_fluxes`.
-/

public section

namespace PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations

open MeasureTheory

private def concentration (d t : ℝ) (_x : Fin 3 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 3 - (d + 2) * t else 3 + 2 * t

private def speciesFlux (d : ℝ) (_t : ℝ) (x : Fin 3 → ℝ) (i : Fin 2) (k : Fin 3) : ℝ :=
  if k = 0 then (if i = 0 then (d + 1) * x 0 else -x 0) else 0

private theorem model (d : ℝ) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun τ => ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
        ∑ i : Fin 2, (1 : ℝ) * concentration d τ x i)
        (-ControlVolumes.boxOutwardFlux (n := 2) 0 1
          (fun x k => ∑ i : Fin 2, (1 : ℝ) * speciesFlux d t x i k)) t)
    ∧ ((∀ t ∈ Set.Ioo (0 : ℝ) 1, ControlVolumes.boxOutwardFlux (n := 2) 0 1
          (fun x k => ∑ i : Fin 2, (1 : ℝ) * speciesFlux d t x i k) = 0)
      → ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ∑ i : Fin 2, (1 : ℝ) * concentration d t₁ x i)
          = ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
            ∑ i : Fin 2, (1 : ℝ) * concentration d t₂ x i) := by
  have hc : ContDiff ℝ 1 (Function.uncurry (concentration d)) := by
    apply contDiff_pi.2
    intro i
    dsimp only [concentration, Function.uncurry]
    split_ifs <;> fun_prop
  have hJ : ContDiff ℝ 1 (Function.uncurry (speciesFlux d)) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro k
    dsimp only [speciesFlux, Function.uncurry]
    split_ifs <;> fun_prop
  have hpde : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      ∀ i : Fin 2,
      deriv (fun τ => concentration d τ x i) t
        + MathlibExt.Probability.FokkerPlanck.divergence (fun y k => speciesFlux d t y i k) x
        = ∑ j : Fin 1, (if i = 0 then (-1 : ℝ) else 1) * (1 : ℝ) := by
    intro t _ x _ i
    have hsp := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul (d + 1)).fderiv
    by_cases hi : i = 0
    · have hdt : deriv (fun τ : ℝ => 3 - (d + 2) * τ) t = -(d + 2) := by
        simp [deriv_const_sub]
      simp only [concentration, speciesFlux, hi, ite_true, Fin.sum_univ_one,
        mul_one, MathlibExt.Probability.FokkerPlanck.divergence,
        MathlibExt.Probability.FokkerPlanck.pderiv, Fin.sum_univ_three,
        Fin.reduceEq, ite_false]
      rw [hdt]
      simp only [hsp, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      norm_num [fderiv_fun_const]
    · have hdt : deriv (fun τ : ℝ => 3 + 2 * τ) t = 2 := by
        simp [deriv_const_add]
      simp only [concentration, speciesFlux, hi, ite_false, Fin.sum_univ_one,
        mul_one, MathlibExt.Probability.FokkerPlanck.divergence,
        MathlibExt.Probability.FokkerPlanck.pderiv, Fin.sum_univ_three,
        Fin.reduceEq, ite_true]
      rw [hdt]
      norm_num [fderiv_fun_neg, (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).fderiv]
  exact PhyslibExt.EarthScience.multispecies_transport_conserved_combinations
    2 1 0 1 (by intro i; norm_num) (Set.Ioo 0 1) isOpen_Ioo (convex_Ioo 0 1)
    (concentration d) (speciesFlux d) (fun i _ => if i = 0 then -1 else 1)
    (fun _ _ => 1) (fun _ => 1) Set.univ isOpen_univ (Set.subset_univ _)
    hc.contDiffOn hJ.contDiffOn (by fun_prop) hpde (by intro j; norm_num [Fin.sum_univ_two])

private theorem weightedFlux (d t : ℝ) :
    ControlVolumes.boxOutwardFlux (n := 2) 0 1
      (fun x k => ∑ i : Fin 2, (1 : ℝ) * speciesFlux d t x i k) = d := by
  simp [ControlVolumes.boxOutwardFlux, speciesFlux, Fin.sum_univ_two, Fin.sum_univ_three,
    Measure.real, Real.volume_Icc_pi]

private theorem storage_changes (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ => ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
      concentration 1 τ x 0 + concentration 1 τ x 1) (-1) t := by
  have h := (model 1).1 t ht
  rw [weightedFlux] at h
  simpa only [Fin.sum_univ_two, one_mul] using h

private theorem total_conserved (t₁ t₂ : ℝ)
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, concentration 0 t₁ x 0 + concentration 0 t₁ x 1)
      = ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
        concentration 0 t₂ x 0 + concentration 0 t₂ x 1 := by
  simpa only [Fin.sum_univ_two, one_mul] using
    (model 0).2 (fun t _ => weightedFlux 0 t) t₁ ht₁ t₂ ht₂

private theorem species_fluxes (t : ℝ) :
    speciesFlux 0 t (1 : Fin 3 → ℝ) 0 0 = 1
      ∧ speciesFlux 0 t (1 : Fin 3 → ℝ) 1 0 = -1 := by
  norm_num [speciesFlux]

end PhyslibExtTest.ContinuumMechanics.MultispeciesTransportConservedCombinations
