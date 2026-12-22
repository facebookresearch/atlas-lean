/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.RankOneLyapunov.Polyhedral
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-! # Common and robust decrease for the same steady-flux zero set -/

open Matrix

@[expose] public section

namespace Domains.Biology.SystemsBiology.RankOneLyapunov

/-- Nonnegative candidates vanish exactly on the stoichiometric kernel. This is
not automatically the intersection of the generator kernels.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, Definition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def SteadyZeroSet {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) (V : (Fin m → ℝ) → ℝ) : Prop :=
  (∀ r, 0 ≤ V r) ∧ ∀ r, V r = 0 ↔ Γ *ᵥ r = 0

/-- Robust weak Dini decrease in the rate-space matrix formulation. It tests the
closed Jacobian cone at every ambient rate vector, as in the Methods formulation,
not just the rate vectors reached by one chosen nonlinear kinetic law.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (4), Definition 1 and Eqs. (17)–(19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def ConeDecrease {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ) (Γ : Matrix (Fin n) (Fin m) ℝ)
    (V : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ D, Allowed A D → ∀ r, DiniNonpositive V r ((D * Γ) *ᵥ r)

/-- Common weak Dini decrease for all the supported rank-at-most-one generators.
The sign being tested is the sign of the upper right slope, not strict negativity.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and S1 Text §1.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def CommonDecrease {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ) (Γ : Matrix (Fin n) (Fin m) ℝ)
    (V : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ j i, 0 < A i j → ∀ r, DiniNonpositive V r (generator Γ j i *ᵥ r)

/-- For any candidate, the cone test implies each single-generator test, since each
supported elementary matrix is in the allowed closed cone.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1, Eqs. (18)–(19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
theorem commonDecrease_of_coneDecrease {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℕ}
    {Γ : Matrix (Fin n) (Fin m) ℝ} {V : (Fin m → ℝ) → ℝ} (h : ConeDecrease A Γ V) :
    CommonDecrease A Γ V := by
  intro j i hi r
  obtain ⟨D, hD, hgen⟩ := allowed_generator A Γ hi
  rw [← hgen]
  exact h D hD r

/-- The exact common-family test for a polyhedral candidate: every active row's
application to every supported generator direction is nonpositive. This tests
*all* active rows at a tied face.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and S1 Text §2.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

Use the right slope of the finite maximum at each rate vector. -/
theorem commonDecrease_poly_iff {n m : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (A : Matrix (Fin n) (Fin m) ℕ) (Γ : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : K → (Fin m → ℝ) →L[ℝ] ℝ) :
    CommonDecrease A Γ (polyValue ℓ) ↔
      ∀ j i, 0 < A i j → ∀ r, ∀ k ∈ activeForms ℓ r, ℓ k (generator Γ j i *ᵥ r) ≤ 0 := by
  constructor
  · intro h j i hi r
    exact (poly_dini_iff ℓ r _).mp (h j i hi r)
  · intro h j i hi r
    exact (poly_dini_iff ℓ r _).mpr (h j i hi r)

/-- The robust cone test and the common-generator test are equivalent for a
finite maximum of linear forms. If both are paired with the same `SteadyZeroSet`
condition, the equivalence holds without a positive-steady-flux assumption.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1, Eqs. (5) and (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

At each active form, apply linearity to the generator sum and use nonnegative
weights. This avoids taking a gradient at nonsmooth points. -/
theorem coneDecrease_poly_iff {n m : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (A : Matrix (Fin n) (Fin m) ℕ) (Γ : Matrix (Fin n) (Fin m) ℝ)
    (ℓ : K → (Fin m → ℝ) →L[ℝ] ℝ) :
    ConeDecrease A Γ (polyValue ℓ) ↔ CommonDecrease A Γ (polyValue ℓ) := by
  refine ⟨commonDecrease_of_coneDecrease, ?_⟩
  intro h D hD r
  apply (poly_dini_iff ℓ r _).mpr
  intro k hk
  rw [mul_eq_generators]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_nonpos
  intro j _
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < A i j
  · exact mul_nonpos_of_nonneg_of_nonpos (hD.1 j i)
      ((poly_dini_iff ℓ r _).mp (h j i hi r) k hk)
  · rw [hD.2 j i (Nat.eq_zero_of_not_pos hi), zero_mul]

/-- At any nonnegative concentration, a polyhedral common certificate passes the
Dini test in the actual rate velocity. This applies to all admissible kinetic
laws, including points on the concentration boundary.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and Eqs. (17)–(19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

Apply the cone equivalence at the allowed Jacobian of the kinetic law. -/
theorem poly_decrease_at_rate {n m : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (A B : Matrix (Fin n) (Fin m) ℕ) (ℓ : K → (Fin m → ℝ) →L[ℝ] ℝ)
    {R : (Fin n → ℝ) → (Fin m → ℝ)} (hR : Admissible A R)
    {x : Fin n → ℝ} (hx : x ∈ orthant n)
    (h : CommonDecrease A (stoichiometry A B) (polyValue ℓ)) :
    DiniNonpositive (polyValue ℓ) (R x) ((rateJacobian R x * stoichiometry A B) *ᵥ R x) :=
  (coneDecrease_poly_iff A (stoichiometry A B) ℓ).mpr h _ ((hR.2.1 x hx).2.2) _

/-- A sum-of-currents candidate weights the magnitudes of the concentration
velocities, not the reaction velocities, by the species weights.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
noncomputable def currentValue {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ)
    (r : Fin m → ℝ) : ℝ := ∑ i, ξ i * |(Γ *ᵥ r) i|

/-- Strictly positive species weights give the correct steady-flux zero set for a
sum-of-currents candidate. This does not by itself imply the decrease condition.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

Every summand is nonnegative and only vanishes when its concentration velocity does. -/
theorem steadyZeroSet_currentValue {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ)
    (ξ : Fin n → ℝ) (hξ : ∀ i, 0 < ξ i) : SteadyZeroSet Γ (currentValue Γ ξ) := by
  have hn (r : Fin m → ℝ) (i : Fin n) : 0 ≤ ξ i * |(Γ *ᵥ r) i| :=
    mul_nonneg (hξ i).le (abs_nonneg _)
  refine ⟨fun r => Finset.sum_nonneg fun i _ => hn r i, ?_⟩
  intro r
  constructor
  · intro h
    funext i
    have hh : ξ i * |(Γ *ᵥ r) i| ≤ currentValue Γ ξ r :=
      Finset.single_le_sum (f := fun j => ξ j * |(Γ *ᵥ r) j|) (fun j _ => hn r j)
        (Finset.mem_univ i)
    rw [h] at hh
    exact abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hh (hn r i))).resolve_left (hξ i).ne')
  · intro h
    simp [currentValue, h]

end Domains.Biology.SystemsBiology.RankOneLyapunov
