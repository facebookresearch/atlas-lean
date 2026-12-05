/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PrEPSpilloverSensitivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for PrEP forward sensitivities and the number needed to treat

Concrete checks of `Domains.Biology.Epidemiology.PrEPSpilloverSensitivity`:

* changing the PrEP fraction of group `0` from `1/2` to `3/4` in a two-group parameter set,
  and the augmented field at a state with distinct entries;
* every entry of the spillover right-hand side and two prevalence derivatives at a state with
  infected `(29, 31)`, susceptibles `(37, 41)` and a sensitivity with entries `(43, 47)` for the
  susceptibles and `(53, 59)` for the infected;
* membership in `nonemptyGroups`, including a state with an empty group;
* the forward sensitivity of an affine solution family;
* the number needed to treat for a quadratic cumulative incidence (`-5/4`), its first-order
  limit for a linear one, and the integration-by-parts identity for `g t = t`.
-/

@[expose] public section

open Filter Topology Matrix

namespace DomainsTest.Biology.Epidemiology.PrEPSpilloverSensitivity

open Domains.Biology.Epidemiology.MultigroupHIVPrEP
  Domains.Biology.Epidemiology.PrEPSpilloverSensitivity

/-- **Two-group test parameters.** Recruitment rates `(2, 3)`, natural death rate `5`, no
disease-induced death, PrEP fractions `(1/2, 1/3)` and transmission matrix `[[13, 17], [19, 23]]`.
-/
noncomputable def Q₀ : Params (Fin 2) where
  recruit := ![2, 3]
  mu := 5
  delta := ![0, 0]
  prep := ![1 / 2, 1 / 3]
  contact := !![13, 17; 19, 23]

/-- **Test state.** Infected `(29, 31)` and susceptibles `(37, 41)`. -/
noncomputable def X₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![29, 31] ![37, 41]

/-- **Test sensitivity.** Entries `(53, 59)` at the infected and `(43, 47)` at the susceptibles.
-/
noncomputable def ϑ₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![53, 59] ![43, 47]

example : (withPrep Q₀ 0 (3 / 4)).prep 0 = 3 / 4 ∧ (withPrep Q₀ 0 (3 / 4)).prep 1 = 1 / 3 := by
  norm_num [withPrep, Q₀]

example : (withPrep Q₀ 1 (1 / 5)).prep 0 = 1 / 2 ∧ (withPrep Q₀ 1 (1 / 5)).prep 1 = 1 / 5 := by
  norm_num [withPrep, Q₀]

example : (withPrep Q₀ 0 (3 / 4)).mu = 5 ∧ (withPrep Q₀ 0 (3 / 4)).recruit 1 = 3 := by
  norm_num [withPrep, Q₀]

example : (augField Q₀ 0 (X₀, 3 / 4)).1 (Sum.inl 0) = -77483 / 3168 ∧
    (augField Q₀ 0 (X₀, 3 / 4)).2 = 0 := by
  refine ⟨?_, rfl⟩
  norm_num [augField, field, fieldOf, withPrep, Q₀, X₀, prevalence, groupSize,
    Fin.sum_univ_two]

example : dPrevalence X₀ ϑ₀ 0 = 119 / 726 ∧ dPrevalence X₀ ϑ₀ 1 = 481 / 2592 := by
  norm_num [dPrevalence, X₀, ϑ₀, groupSize]

example : spilloverRHS Q₀ 0 X₀ ϑ₀ (Sum.inl 0) = -12787 / 792 := by
  norm_num [spilloverRHS, Q₀, X₀, ϑ₀, prevalence, groupSize, Fin.sum_univ_two]

example : spilloverRHS Q₀ 0 X₀ ϑ₀ (Sum.inl 1) = 119698 / 99 := by
  norm_num [spilloverRHS, Q₀, X₀, ϑ₀, prevalence, groupSize, Fin.sum_univ_two]

example : spilloverRHS Q₀ 0 X₀ ϑ₀ (Sum.inr 0) = -367373 / 792 := by
  norm_num [spilloverRHS, Q₀, X₀, ϑ₀, prevalence, groupSize, Fin.sum_univ_two]

example : spilloverRHS Q₀ 0 X₀ ϑ₀ (Sum.inr 1) = -172168 / 99 := by
  norm_num [spilloverRHS, Q₀, X₀, ϑ₀, prevalence, groupSize, Fin.sum_univ_two]

example : ((X₀, 1 / 2) : (Fin 2 ⊕ Fin 2 → ℝ) × ℝ) ∈ nonemptyGroups := by
  intro m
  fin_cases m <;> norm_num [groupSize, X₀]

example : ((Sum.elim ![1, 0] ![-1, 2], 0) : (Fin 2 ⊕ Fin 2 → ℝ) × ℝ) ∉ nonemptyGroups :=
  fun h => h 0 (by norm_num [groupSize])

/-- **An affine solution family.** `θ (t, z) = (z.1 + z.2 • v, z.2)` for a fixed state `v`. -/
noncomputable def θv (v : Fin 2 ⊕ Fin 2 → ℝ) (q : ℝ × ((Fin 2 ⊕ Fin 2 → ℝ) × ℝ)) :
    (Fin 2 ⊕ Fin 2 → ℝ) × ℝ :=
  (q.2.1 + q.2.2 • v, q.2.2)

example (v x₀ : Fin 2 ⊕ Fin 2 → ℝ) (e t : ℝ) : sensitivity (θv v) x₀ e t = v := by
  have h : HasFDerivAt (fun z : (Fin 2 ⊕ Fin 2 → ℝ) × ℝ => θv v (t, z))
      (((ContinuousLinearMap.fst ℝ _ _) + (ContinuousLinearMap.snd ℝ _ _).smulRight v).prod
        (ContinuousLinearMap.snd ℝ _ _)) (x₀, e) := by
    have h1 := ((ContinuousLinearMap.fst ℝ (Fin 2 ⊕ Fin 2 → ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin 2 ⊕ Fin 2 → ℝ) ℝ).smulRight v).hasFDerivAt (x := (x₀, e))
    have h2 := (ContinuousLinearMap.snd ℝ (Fin 2 ⊕ Fin 2 → ℝ) ℝ).hasFDerivAt (x := (x₀, e))
    exact h1.prodMk h2
  simp [sensitivity, h.fderiv]

example : nnt 10 (fun E => E ^ 2) 3 2 = -5 / 4 := by norm_num [nnt]

example : Tendsto (nnt 10 (fun E => 3 * E + 1) 2) (𝓝[≠] 0) (𝓝 (-10 / 3)) :=
  tendsto_nnt (by simpa using ((hasDerivAt_id (2 : ℝ)).const_mul 3).add_const 1) (by norm_num)

example (μ T : ℝ) : ∫ t in (0 : ℝ)..T, ((1 : ℝ) + μ * t) = T + μ * ∫ t in (0 : ℝ)..T, t :=
  integral_add_mul_eq (fun t _ => hasDerivAt_id t) intervalIntegrable_const rfl

end DomainsTest.Biology.Epidemiology.PrEPSpilloverSensitivity
