/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RankOneLyapunov.Common
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Small exact fixtures for the rank-one Lyapunov test -/

open Matrix
open Domains.Biology.SystemsBiology.RankOneLyapunov

private def reactants : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 0], ![0, 1]]
private def products : Matrix (Fin 2) (Fin 2) ℕ := ![![0, 1], ![1, 0]]
private def rates : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 3]]

-- Unequal weights distinguish the reaction rows and the order of the product.
example : Allowed reactants rates ∧
    (rates * stoichiometry reactants products) *ᵥ ![1, 4] = ![6, -9] := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro j i
      fin_cases j <;> fin_cases i <;> norm_num [rates]
    · intro j i h
      fin_cases j <;> fin_cases i <;> norm_num [reactants] at h <;> norm_num [rates]
  · rw [← Matrix.mulVec_mulVec]
    funext j
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      stoichiometry, reactants, products, rates]

-- The identity rate law uses one coordinate per reaction, including at the boundary.
example : Admissible reactants (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) := by
  have hJ {x : Fin 2 → ℝ} (hx : x ∈ orthant 2) (j i : Fin 2) :
      rateJacobian id x j i = if j = i then 1 else 0 := by
    unfold rateJacobian
    rw [fderivWithin_id (uniqueDiffOn_orthant 2 x hx)]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  refine ⟨contDiff_id.contDiffOn, ?_, ?_⟩
  · intro x hx
    refine ⟨hx, ?_, ⟨?_, ?_⟩⟩
    · intro j i h hi
      fin_cases j <;> fin_cases i <;> norm_num [reactants] at h <;> exact hi
    · intro j i
      rw [hJ hx]
      split <;> norm_num
    · intro j i h
      rw [hJ hx]
      fin_cases j <;> fin_cases i <;> norm_num [reactants] at h <;> norm_num
  · intro x hx j i h
    have hnon : x ∈ orthant 2 := fun k => (hx k).le
    rw [hJ hnon]
    fin_cases j <;> fin_cases i <;> norm_num [reactants] at h <;> norm_num

-- A positive derivative at a nonreactant is forbidden, as is a negative supported derivative.
example : ¬ Allowed reactants (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ Allowed reactants (![![-1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro hd
    have h := hd.2 0 1 (by norm_num [reactants])
    norm_num at h
  · intro hd
    have h := hd.1 0 0
    norm_num at h

-- The second supported ray puts only the negative second-species velocity in reaction slot 1.
example : generator (stoichiometry reactants products) 1 1 *ᵥ ![1, 4] = ![0, -3] := by
  funext j
  rw [generator_mulVec]
  fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    stoichiometry, reactants, products]

-- Species weights and absolute values both matter. Without abs this would be -9.
example : currentValue (stoichiometry reactants products) ![2, 5] ![1, 4] = 21 := by
  norm_num [currentValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometry,
    reactants, products]

private def catalystA : Matrix (Fin 2) (Fin 1) ℕ := ![![1], ![0]]
private def catalystB : Matrix (Fin 2) (Fin 1) ℕ := ![![1], ![1]]

-- X → X + Y: X is the sole reactant, but its net row is zero. The product-only
-- row is nonzero and invisible to the generator kernel, even at positive rates.
example : (∀ j i, 0 < catalystA i j →
      generator (stoichiometry catalystA catalystB) j i *ᵥ ![1] = 0) ∧
    stoichiometry catalystA catalystB *ᵥ ![1] ≠ 0 := by
  constructor
  · rw [jointKernel_iff_reactant_rows]
    intro i hi
    fin_cases i
    · norm_num [Matrix.mulVec, dotProduct, stoichiometry, catalystA, catalystB]
    · obtain ⟨j, hj⟩ := hi
      fin_cases j
      norm_num [catalystA] at hj
  · intro he
    have h := congrFun he (1 : Fin 2)
    norm_num [Matrix.mulVec, dotProduct, stoichiometry, catalystA, catalystB] at h

private noncomputable def halfForms (k : Bool) : ℝ →L[ℝ] ℝ :=
  if k then ContinuousLinearMap.id ℝ ℝ else 0

private theorem halfValue_nonpos {r : ℝ} (hr : r ≤ 0) : polyValue halfForms r = 0 := by
  apply le_antisymm
  · apply Finset.sup'_le _ _
    intro b _
    cases b
    · simp [halfForms]
    · exact hr
  · have h : halfForms false r ≤ polyValue halfForms r :=
      Finset.le_sup' (fun b => halfForms b r) (Finset.mem_univ false)
    rwa [show halfForms false r = 0 by simp [halfForms]] at h

-- Both faces are active at zero. Keeping only the zero face would miss this increase.
example : ¬ DiniNonpositive (polyValue halfForms) 0 2 := by
  intro h
  have hk : true ∈ activeForms halfForms 0 := by
    simp [activeForms, halfForms, halfValue_nonpos le_rfl]
  have hv := (poly_dini_iff halfForms 0 2).mp h true hk
  norm_num [halfForms] at hv

-- At a negative base point the positive-slope form is inactive; zero slope is allowed.
example : DiniNonpositive (polyValue halfForms) (-1) 2 := by
  apply (poly_dini_iff halfForms (-1) 2).mpr
  intro k hk
  cases k
  · simp [halfForms]
  · norm_num [activeForms, halfForms, halfValue_nonpos (by norm_num : (-1 : ℝ) ≤ 0)] at hk

private noncomputable def imbalance : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)

private noncomputable def signedRows (b : Bool) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  if b then imbalance else -imbalance

-- The absolute imbalance is a common certificate for the reversible pair.
-- Apply the proved equivalence, not a chosen-kinetics computation.
example : ConeDecrease reactants (stoichiometry reactants products) (polyValue signedRows) := by
  apply (coneDecrease_poly_iff _ _ _).mpr
  rw [commonDecrease_poly_iff]
  intro j i hj r b hb
  have he : signedRows b r = polyValue signedRows r := by simpa [activeForms] using hb
  have hmax (a : Bool) : signedRows a r ≤ signedRows b r :=
    (Finset.le_sup' (fun k => signedRows k r) (Finset.mem_univ a)).trans_eq he.symm
  have hv : imbalance (generator (stoichiometry reactants products) j i *ᵥ r) = -imbalance r := by
    simp only [imbalance, sub_apply, ContinuousLinearMap.proj_apply, generator_mulVec]
    fin_cases j <;> fin_cases i <;> norm_num [reactants] at hj <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometry, reactants, products] <;>
      ring
  cases b
  · have h : imbalance r ≤ -imbalance r := hmax true
    change -imbalance (generator (stoichiometry reactants products) j i *ᵥ r) ≤ 0
    rw [hv]
    linarith
  · have h : -imbalance r ≤ imbalance r := hmax false
    change imbalance (generator (stoichiometry reactants products) j i *ᵥ r) ≤ 0
    rw [hv]
    linarith

private def reactantsWithUnused : Matrix (Fin 3) (Fin 2) ℕ := ![![1, 0], ![0, 1], ![0, 0]]
private def productsWithUnused : Matrix (Fin 3) (Fin 2) ℕ := ![![0, 1], ![1, 0], ![0, 0]]

-- The third species is not a reactant. A positive steady flux lets the theorem
-- infer agreement of the two kernels for arbitrary rates, not just at that flux.
example (r : Fin 2 → ℝ) :
    let Γ := stoichiometry reactantsWithUnused productsWithUnused
    (∀ j i, 0 < reactantsWithUnused i j → generator Γ j i *ᵥ r = 0) ↔ Γ *ᵥ r = 0 := by
  apply jointKernel_iff_of_positiveFlux
  refine ⟨![1, 1], ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stoichiometry,
      reactantsWithUnused, productsWithUnused]
