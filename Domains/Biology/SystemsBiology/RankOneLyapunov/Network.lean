/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The rank-one cone of reaction-coordinate fields -/

open Matrix

@[expose] public section

namespace Domains.Biology.SystemsBiology.RankOneLyapunov

/-- Net stoichiometry is products minus reactants, with subtraction in the reals.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, Eq. (16)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def stoichiometry {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (B i j : ℝ) - A i j

/-- The elementary matrix for species `i` in reaction `j`, followed by the
stoichiometry matrix. It has only row `j` possibly nonzero (rank at most one).

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and Eq. (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def generator {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => if a = j then Γ i b else 0

/-- In rate coordinates the generator puts the `i`th concentration velocity into
coordinate `j` and leaves all other coordinates zero.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and Eq. (19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

This is the outer-product action. -/
theorem generator_mulVec {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n)
    (r : Fin m → ℝ) (a : Fin m) :
    (generator Γ j i *ᵥ r) a = if a = j then (Γ *ᵥ r) i else 0 := by
  by_cases h : a = j <;> simp [generator, Matrix.mulVec, dotProduct, h]

/-- The closed cone of allowable rate derivatives: nonnegative on reactant pairs
and zero elsewhere. Actual admissible kinetics have strict entries on reactant
pairs in the interior, but the closed cone includes its boundary rays.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, AK3–AK4 and Definition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def Allowed {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ) (D : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ j i, 0 ≤ D j i) ∧ ∀ j i, A i j = 0 → D j i = 0

/-- Multiplication by stoichiometry decomposes entrywise on the elementary matrices.
On the allowed cone the nonreactant terms are zero and the surviving weights are
nonnegative. The summands are generators, not necessarily distinct extreme rays.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eqs. (18)–(19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

The matrix identity itself holds before imposing any sign conditions. -/
theorem mul_eq_generators {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    D * Γ = ∑ j, ∑ i, D j i • generator Γ j i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [generator]
  · intro j _ hj
    simp [generator, Ne.symm hj]
  · simp

/-- The matrix with one supported entry equal to one belongs to the closed cone.
Its product with stoichiometry is the specified generator.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eqs. (18)–(19)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

The supported positions are exactly `A i j > 0`, not `A i j = 0`. -/
theorem allowed_generator {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ)
    (Γ : Matrix (Fin n) (Fin m) ℝ) {j : Fin m} {i : Fin n} (h : 0 < A i j) :
    ∃ D, Allowed A D ∧ D * Γ = generator Γ j i := by
  let D : Matrix (Fin m) (Fin n) ℝ := fun a b => if a = j ∧ b = i then 1 else 0
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    simp only [D]
    split <;> positivity
  · intro a b hz
    have hn : ¬(a = j ∧ b = i) := by rintro ⟨rfl, rfl⟩; exact h.ne' hz
    simp [D, hn]
  · ext a b
    rw [Matrix.mul_apply]
    by_cases ha : a = j
    · subst a
      simp [D, generator, ite_mul]
    · simp [D, generator, ha]

/-- The common kernel tests exactly the rows of the concentration velocity
corresponding to species that occur as reactants at least once.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Theorem 1 and S1 Text §1.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

A product-only species contributes no generator row. -/
theorem jointKernel_iff_reactant_rows {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ)
    (Γ : Matrix (Fin n) (Fin m) ℝ) (r : Fin m → ℝ) :
    (∀ j i, 0 < A i j → generator Γ j i *ᵥ r = 0) ↔
      ∀ i, (∃ j, 0 < A i j) → (Γ *ᵥ r) i = 0 := by
  constructor
  · intro h i ⟨j, hj⟩
    simpa [generator_mulVec] using congrFun (h j i hj) j
  · intro h j i hi
    funext a
    simp [generator_mulVec, h i ⟨j, hi⟩]

/-- A strictly positive steady flux, the article's AS1 condition.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, AS1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def PositiveFlux {n m : ℕ} (Γ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ w : Fin m → ℝ, (∀ j, 0 < w j) ∧ Γ *ᵥ w = 0

/-- With a positive steady flux, the intersection of the supported generator
kernels is exactly the stoichiometric kernel. Without that assumption or another
reason for the unused rows to be redundant, the two kernels can differ.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, AS1 and S1 Text §1.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

A species with no reactant entry has a nonnegative net row. A zero inner product
with a strictly positive flux forces that whole row to vanish. -/
theorem jointKernel_iff_of_positiveFlux {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℕ)
    (hflux : PositiveFlux (stoichiometry A B)) (r : Fin m → ℝ) :
    (∀ j i, 0 < A i j → generator (stoichiometry A B) j i *ᵥ r = 0) ↔
      stoichiometry A B *ᵥ r = 0 := by
  rw [jointKernel_iff_reactant_rows]
  obtain ⟨w, hw, hz⟩ := hflux
  constructor
  · intro h
    funext i
    by_cases hi : ∃ j, 0 < A i j
    · exact h i hi
    · have ha (j : Fin m) : A i j = 0 := by
        exact Nat.eq_zero_of_not_pos fun h => hi ⟨j, h⟩
      have hs : ∑ j, (B i j : ℝ) * w j = 0 := by
        simpa [Matrix.mulVec, dotProduct, stoichiometry, ha] using congrFun hz i
      have hb (j : Fin m) : (B i j : ℝ) = 0 := by
        have hp : (B i j : ℝ) * w j ≤ ∑ k, (B i k : ℝ) * w k :=
          Finset.single_le_sum (f := fun k => (B i k : ℝ) * w k)
            (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hw k).le) (Finset.mem_univ j)
        rw [hs] at hp
        exact le_antisymm (nonpos_of_mul_nonpos_left hp (hw j)) (by positivity)
      simp [Matrix.mulVec, dotProduct, stoichiometry, ha, hb]
  · intro h i _
    exact congrFun h i

/-- Concentrations (or rates) in the closed nonnegative orthant.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, Kinetics](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Within-orthant derivatives are unique even at zero concentrations.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, AK1–AK3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

The closed orthant is convex and contains the open set of positive coordinates. -/
theorem uniqueDiffOn_orthant (n : ℕ) : UniqueDiffOn ℝ (orthant n) := by
  apply uniqueDiffOn_convex (convex_Ici (𝕜 := ℝ) (0 : Fin n → ℝ))
  let U : Set (Fin n → ℝ) := ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Ioi 0
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_Ioi.preimage (continuous_apply i)
  have hs : U ⊆ orthant n := by
    intro x hx i
    exact (Set.mem_iInter.mp hx i : 0 < x i).le
  exact ⟨fun _ => 1, interior_maximal hs ho (by simp [U])⟩

/-- The Jacobian of a rate map, with reactions indexing rows and species indexing
columns. The column is the Fréchet derivative within the concentration orthant
applied to the corresponding coordinate vector.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, Eqs. (17)–(18)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
noncomputable def rateJacobian {n m : ℕ} (R : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ := fun j i => fderivWithin ℝ R (orthant n) x (Pi.single i 1) j

/-- Admissible kinetics on the nonnegative orthant: smooth rate laws, nonnegative
rates, zero when a reactant is absent, and the AK3–AK4 Jacobian conditions.
At boundary points the differentiability and derivative are taken within the orthant.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Methods, AK1–AK4](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
def Admissible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℕ)
    (R : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ContDiffOn ℝ 1 R (orthant n) ∧
  (∀ x ∈ orthant n,
    (∀ j, 0 ≤ R x j) ∧ (∀ j i, 0 < A i j → x i = 0 → R x j = 0) ∧
      Allowed A (rateJacobian R x)) ∧
  ∀ x, (∀ i, 0 < x i) → ∀ j i, 0 < A i j → 0 < rateJacobian R x j i

private theorem coordinate_matrix_mulVec {n m : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (v : Fin n → ℝ) :
    (fun j i => L (Pi.single i 1) j : Matrix (Fin m) (Fin n) ℝ) *ᵥ v = L v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
    exact LinearMap.sum_single_apply (fun _ : Fin n => ℝ) v
  funext j
  calc
    _ = (∑ i, L (v i • Pi.single i (1 : ℝ))) j := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    _ = _ := by rw [← map_sum, hv]

/-- The rate velocity along a concentration trajectory is the allowed Jacobian
multiplied by stoichiometry and by the current rate vector.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (17)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

This is the chain rule within the orthant, followed by the coordinate matrix formula. -/
theorem rate_velocity {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℕ)
    {R : (Fin n → ℝ) → (Fin m → ℝ)} (hR : Admissible A R) {x : ℝ → (Fin n → ℝ)}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hx : Set.MapsTo x s (orthant n))
    (hd : HasDerivWithinAt x (stoichiometry A B *ᵥ R (x t)) s t) :
    HasDerivWithinAt (R ∘ x)
      ((rateJacobian R (x t) * stoichiometry A B) *ᵥ R (x t)) s t := by
  have hdiff := hR.1.differentiableOn_one (x t) (hx ht)
  rw [← Matrix.mulVec_mulVec]
  unfold rateJacobian
  rw [coordinate_matrix_mulVec]
  exact hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hd hx

end Domains.Biology.SystemsBiology.RankOneLyapunov
