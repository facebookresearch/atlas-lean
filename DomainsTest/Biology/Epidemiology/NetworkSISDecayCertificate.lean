/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NetworkSISDecayCertificate
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Tests for the decay-rate certificates of the network SIS and COVID-19 models

* The mixing matrix of two locations with time fractions `τ = !![3/4, 1/4; 1/2, 1/2]` and
  populations `N = (2, 1)` is `!![11/16, 5/16; 5/8, 3/8]` (not symmetric), and a location nobody
  visits contributes `0`.
* The commuting field with `β = 2`, `γ = 1/3` at `x = (1/2, 1/4)` is `(49/192, 101/192)`, the
  network SIS field of `β` times the mixing matrix.
* The entries of `M(σ)` for `A = !![1, 2; 3, 4]`, `σ = (1/2, 1/5)` and rates `β_a = 2`, `β_s = 3`,
  `ε = 5`, `r_a = 7`, `r_s = 11`, with `σ` scaling the rows of `A`.
* Two explicit solutions of the two-class model: one without transmission
  (`xa = e^{-3t}`, `xs = e^{-3t} - e^{-5t}` with `ε = 2`, `r_a = 1`, `r_s = 5`) and one where
  location `0` is infected by the symptomatic class of location `1`
  (`s₀ = exp(e^{-t} - 1)`, `xa₀ = 1 - s₀`, `xs₁ = e^{-t}`). Three triples with asymptomatic
  transmission are not solutions: constant susceptibles, constant susceptibles beside a balanced
  asymptomatic class, where only the susceptible equation fails, and `s = e^{-2t}` beside a
  constant asymptomatic class, where only the asymptomatic equation fails.
* The decay certificate and its converse for `A = !![0, 1; 1, 0]`, `β = 1` and `γ = 2` (resp.
  `γ = 1/2`), separately and through `decay_rate_certificate_and_converse`, which also applies
  with no location and to a single location with no contact, `A = (0)`.
-/

@[expose] public section

open Real Matrix
open scoped Matrix
open MathlibExt.Biology.Ecology MetaMathlibExt.Matrix
open Domains.Biology.Epidemiology.NetworkSISDecayCertificate

namespace DomainsTest.Biology.Epidemiology.NetworkSISDecayCertificate

/-! ### The mixing matrix and the commuting field -/

/-- Time fractions of two locations. -/
noncomputable abbrev τ : Matrix (Fin 2) (Fin 2) ℝ := !![3/4, 1/4; 1/2, 1/2]

/-- Populations of the two locations. -/
abbrev N : Fin 2 → ℝ := ![2, 1]

-- `a_ij = ∑_l τ_il τ_jl N_j / ∑_k N_k τ_kl` with location totals `2` and `1`.
theorem mixingMatrix_τ_N : mixingMatrix τ N = !![11/16, 5/16; 5/8, 3/8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixingMatrix, Fin.sum_univ_two] <;> norm_num

-- The matrix is not symmetric: `a_01 = 5/16`, not `a_10 = 5/8`.
example : mixingMatrix τ N 0 1 ≠ 5 / 8 := by
  rw [mixingMatrix_τ_N]
  norm_num

-- The factorization `A = τ D₁ τᵀ D₂` at these data.
example : τ * (diagonal (fun l => (∑ k, N k * τ k l)⁻¹) * τᵀ * diagonal N) =
    !![11/16, 5/16; 5/8, 3/8] := by
  rw [← mixingMatrix_eq_mul, mixingMatrix_τ_N]

-- A location that nobody visits (total `0`) contributes `0`.
example : mixingMatrix !![1, 0; 1, 0] ![1, 3] = !![1/4, 3/4; 1/4, 3/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixingMatrix, Fin.sum_univ_two] <;> norm_num

/-- An infected state of the two locations. -/
noncomputable abbrev x₀ : Fin 2 → ℝ := ![1/2, 1/4]

-- Prevalences `7/16` and `3/8` among those present give the field `(49/192, 101/192)`.
theorem commuterField_value : commuterField 2 (1/3) τ N x₀ = ![49/192, 101/192] := by
  ext i
  fin_cases i <;> simp [commuterField, Fin.sum_univ_two] <;> norm_num

example : commuterField 2 (1/3) τ N x₀ 0 ≠ 101 / 192 := by
  rw [commuterField_value]
  norm_num

-- The same value from the network SIS field with the mixing matrix.
example : LevinsNetwork.field ((2 : ℝ) • mixingMatrix τ N) (fun _ => 1/3) x₀ =
    ![49/192, 101/192] := by
  rw [← commuterField_eq, commuterField_value]

-- A location that nobody visits adds no infection.
example : commuterField 1 0 !![1, 0; 1, 0] ![1, 3] ![1/2, 1/2] = ![1/4, 1/4] := by
  ext i
  fin_cases i <;> simp [commuterField, Fin.sum_univ_two] <;> norm_num

/-! ### The matrix `M(σ)` of the two-class model -/

/-- An asymmetric mixing matrix. -/
abbrev A₄ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

-- `σ` scales the rows of `A`: the block entries for `σ = (1/2, 1/5)`.
theorem covidMatrix_value : covidMatrix A₄ 2 3 5 7 11 ![1/2, 1/5] =
    fromBlocks !![-11, 2; 6/5, -52/5] !![3/2, 3; 9/5, 12/5] !![5, 0; 0, 5]
      !![-11, 0; 0, -11] := by
  ext k l
  rcases k with i | i <;> rcases l with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [covidMatrix, diagonal_mul] <;> norm_num

-- Scaling the columns instead would give `3 · 3 · 1/2 = 9/2` at this entry.
example : covidMatrix A₄ 2 3 5 7 11 ![1/2, 1/5] (.inl 1) (.inr 0) ≠ 9 / 2 := by
  rw [covidMatrix_value]
  norm_num

/-! ### Solutions of the two-class model -/

-- Without transmission, `xa = e^{-3t}` and `xs = e^{-3t} - e^{-5t}` for `ε = 2`, `r_a = 1`,
-- `r_s = 5`.
example : IsCovidSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) (1/2) (1/3) 2 1 5 (fun _ => ![1/2])
    (fun t => ![exp (-3 * t)]) (fun t => ![exp (-3 * t) - exp (-5 * t)]) where
  hasDerivAt_s t _ := by
    refine (hasDerivAt_const t (![1/2] : Fin 1 → ℝ)).congr_deriv ?_
    ext i
    simp
  hasDerivAt_xa t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    refine ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp.congr_deriv ?_
    simp
    ring
  hasDerivAt_xs t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    have h3 := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    have h5 := ((hasDerivAt_id t).const_mul (-5 : ℝ)).exp
    refine (h3.sub h5).congr_deriv ?_
    simp
    ring

/-- Location `0` is infected by symptomatic residents of location `1`. -/
abbrev A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

-- With `β_a = 0`, `β_s = 1`, `ε = r_a = 0` and `r_s = 1`: `xs₁ = e^{-t}`,
-- `s₀ = exp(e^{-t} - 1)` and `xa₀ = 1 - s₀`.
example : IsCovidSolution A₁ 0 1 0 0 1
    (fun t => ![exp (exp (-t) - 1), 1]) (fun t => ![1 - exp (exp (-t) - 1), 0])
    (fun t => ![0, exp (-t)]) where
  hasDerivAt_s t _ := by
    have he : HasDerivAt (fun s => exp (exp (-s) - 1)) (exp (exp (-t) - 1) * -exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp.sub_const 1).exp
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine he.congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
  hasDerivAt_xa t _ := by
    have he : HasDerivAt (fun s => exp (exp (-s) - 1)) (exp (exp (-t) - 1) * -exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp.sub_const 1).exp
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine (he.const_sub 1).congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
  hasDerivAt_xs t _ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp
    · refine (hasDerivAt_neg t).exp.congr_deriv ?_
      simp

-- Constant susceptibles beside asymptomatic infected who transmit (`β_a = 2`) are no solution:
-- the susceptible fraction must fall at rate `2`.
example : ¬ IsCovidSolution (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 0 0 0 0 (fun _ => ![1])
    (fun _ => ![1]) (fun _ => ![0]) := by
  intro h
  have h1 := (h.hasDerivAt_s 0 le_rfl).unique (hasDerivAt_const (0 : ℝ) (![1] : Fin 1 → ℝ))
  have h2 := congrFun h1 0
  simp [mulVec, dotProduct] at h2

-- With `r_a = 2` the asymptomatic class is balanced (`xa' = 1 · 2 · 1 - 2 · 1 = 0`), so only the
-- susceptible equation fails: transmission by the asymptomatic class must lower `s`.
example : ¬ IsCovidSolution (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 0 0 2 0 (fun _ => ![1])
    (fun _ => ![1]) (fun _ => ![0]) := by
  intro h
  have h1 := (h.hasDerivAt_s 0 le_rfl).unique (hasDerivAt_const (0 : ℝ) (![1] : Fin 1 → ℝ))
  have h2 := congrFun h1 0
  simp [mulVec, dotProduct] at h2

-- Here `s = e^{-2t}` solves the susceptible equation, so only the asymptomatic equation fails:
-- transmission by the asymptomatic class must raise `xa` at rate `s · 2 · xa = 2` at `t = 0`.
example : ¬ IsCovidSolution (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 0 0 0 0 (fun t => ![exp (-2 * t)])
    (fun _ => ![1]) (fun _ => ![0]) := by
  intro h
  have h1 := (h.hasDerivAt_xa 0 le_rfl).unique (hasDerivAt_const (0 : ℝ) (![1] : Fin 1 → ℝ))
  have h2 := congrFun h1 0
  simp [mulVec, dotProduct] at h2

/-! ### The decay certificate and its converse -/

/-- Two locations that mix only with each other. -/
abbrev A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem hA₂ : A₂.IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ A₂ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by norm_num, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨2, by norm_num, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

-- For `β = 1`, `γ = 2` every eigenvalue of `A₂ - 2 I` has real part at most `-1`.
theorem spectrum_le : ∀ μ ∈ spectrum ℂ
    (((1 : ℝ) • A₂ - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ)),
    μ.re ≤ -1 := by
  have hW : ∀ i j, i ≠ j →
      0 ≤ ((1 : ℝ) • A₂ - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hirr : IsSupportIrreducible
      ((1 : ℝ) • A₂ - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro i j
    by_cases h : i = j
    · subst h
      exact .refl
    · refine Relation.ReflTransGen.single ⟨h, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
  have hu : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have huW : ![1, 1] ᵥ* ((1 : ℝ) • A₂ - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (-1 : ℝ) • ![1, 1] := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
      norm_num
  exact (hirr.forall_re_le_iff hW hu huW (-1)).2 le_rfl

-- The certificate gives a positive combination that decays at rate `1`, here along the
-- disease-free solution.
example : ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
    v ⬝ᵥ (fun _ : ℝ => (0 : Fin 2 → ℝ)) t ≤
      exp (-(1 * (t - t₀))) * v ⬝ᵥ (fun _ : ℝ => (0 : Fin 2 → ℝ)) t₀ := by
  obtain ⟨r, v, hv, -, -, hdec⟩ := exists_decay_of_forall_re_le hA₂ (β := 1) (γ := 2)
    (by norm_num) (by norm_num) spectrum_le
  refine ⟨v, hv, fun t₀ t ht₀ ht => hdec (fun _ => 0) ⟨fun s _ => ?_⟩ (fun i => by simp) t₀ t
    ht₀ ht⟩
  simpa using hasDerivAt_const s (0 : Fin 2 → ℝ)

-- For `β = 1`, `γ = 1/2` the eigenvalue `1/2` (eigenvector `(1, 1)`) exceeds `0`, so some
-- initial state has no positive combination decaying at rate `0` (none is nonincreasing).
example : ∃ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i ∧ x₀ i ≤ 1) ∧ ∃ x : ℝ → Fin 2 → ℝ,
    LevinsNetwork.IsSolution ((1 : ℝ) • A₂) (fun _ => 1/2) x ∧ x 0 = x₀ ∧
      ∃ t > 0, exp (-(0 * t)) * (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x 0 < (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x t := by
  have hμ : ∃ μ ∈ spectrum ℂ (((1 : ℝ) • A₂ - (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (algebraMap ℝ ℂ)), -0 < μ.re := by
    refine ⟨((1/2 : ℝ) : ℂ), mem_spectrum_of_mulVec_eq_smul (v := ![1, 1])
      (fun h => by simpa using congrFun h 0) ?_, by norm_num⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
      norm_num
  obtain ⟨x₀, hx₀, ⟨x, hx, hx0⟩, hno⟩ := exists_not_decay_of_lt_re hA₂ (β := 1) (γ := 1/2)
    (α := 0) (by norm_num) (by norm_num) hμ
  exact ⟨x₀, hx₀, x, hx, hx0, hno x hx hx0 ![1, 1] (fun i => by fin_cases i <;> norm_num)⟩

-- Both parts at once: for `β = 1` and `γ = 2` the first part gives a positive combination
-- that decays at rate `1` along the disease-free solution, and for `γ = 1/2` the second part
-- gives an initial state from which `(1, 1)` does not decay at rate `0`.
example : (∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
      v ⬝ᵥ (fun _ : ℝ => (0 : Fin 2 → ℝ)) t ≤
        exp (-(1 * (t - t₀))) * v ⬝ᵥ (fun _ : ℝ => (0 : Fin 2 → ℝ)) t₀) ∧
    ∃ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i ∧ x₀ i ≤ 1) ∧ ∃ x : ℝ → Fin 2 → ℝ,
      LevinsNetwork.IsSolution ((1 : ℝ) • A₂) (fun _ => 1/2) x ∧ x 0 = x₀ ∧
        ∃ t > 0, exp (-(0 * t)) * (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x 0 <
          (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x t := by
  obtain ⟨r, v, hv, -, -, hdec⟩ := (decay_rate_certificate_and_converse (Or.inl hA₂) (β := 1)
    (γ := 2) (α := 1) (by norm_num) (by norm_num)).1 spectrum_le
  have hμ : ∃ μ ∈ spectrum ℂ (((1 : ℝ) • A₂ - (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      (algebraMap ℝ ℂ)), -0 < μ.re := by
    refine ⟨((1/2 : ℝ) : ℂ), mem_spectrum_of_mulVec_eq_smul (v := ![1, 1])
      (fun h => by simpa using congrFun h 0) ?_, by norm_num⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
      norm_num
  obtain ⟨x₀, hx₀, ⟨x, hx, hx0⟩, hno⟩ := (decay_rate_certificate_and_converse (Or.inl hA₂)
    (β := 1) (γ := 1/2) (α := 0) (by norm_num) (by norm_num)).2 hμ
  refine ⟨⟨v, hv, fun t₀ t ht₀ ht => hdec (fun _ => 0) ⟨fun s _ => ?_⟩ (fun i => by simp) t₀ t
    ht₀ ht⟩, x₀, hx₀, x, hx, hx0, hno x hx hx0 ![1, 1] (fun i => by fin_cases i <;> norm_num)⟩
  simpa using hasDerivAt_const s (0 : Fin 2 → ℝ)

-- With no location the matrix has no eigenvalue, so the first part applies for every `α`.
example (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.IsIrreducible) (α : ℝ) :
    ∃ (r : ℝ) (v : Fin 0 → ℝ), (∀ i, 0 < v i) ∧ v ᵥ* ((0 : ℝ) • A - (0 : ℝ) • 1) = r • v ∧
      (∀ μ ∈ spectrum ℂ (((0 : ℝ) • A - (0 : ℝ) • (1 : Matrix (Fin 0) (Fin 0) ℝ)).map
        (algebraMap ℝ ℂ)), μ.re ≤ r) ∧
      ∀ x : ℝ → Fin 0 → ℝ, LevinsNetwork.IsSolution ((0 : ℝ) • A) (fun _ => 0) x →
        (∀ i, x 0 i ∈ Set.Icc 0 1) → ∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t →
          v ⬝ᵥ x t ≤ exp (-(α * (t - t₀))) * v ⬝ᵥ x t₀ :=
  (decay_rate_certificate_and_converse (Or.inl hA) (α := α) le_rfl le_rfl).1
    fun μ hμ => by simp [spectrum.of_subsingleton] at hμ

-- A single location with no contact, `A = (0)`, is not irreducible, yet with `β = 1` and
-- `γ = 1/2` the eigenvalue `-1/2` of `β A - γ I` exceeds `-1`, and the second part gives an
-- initial state from which `x(t)` does not decay at rate `1`.
example : ∃ x₀ : Fin 1 → ℝ, (∀ i, 0 < x₀ i ∧ x₀ i ≤ 1) ∧ ∃ x : ℝ → Fin 1 → ℝ,
      LevinsNetwork.IsSolution ((1 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1/2) x ∧
        x 0 = x₀ ∧ ∃ t > 0, exp (-(1 * t)) * (![1] : Fin 1 → ℝ) ⬝ᵥ x 0 <
          (![1] : Fin 1 → ℝ) ⬝ᵥ x t := by
  have hμ : ∃ μ ∈ spectrum ℂ (((1 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1/2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)), -1 < μ.re := by
    refine ⟨((-1/2 : ℝ) : ℂ), mem_spectrum_of_mulVec_eq_smul (v := ![1])
      (fun h => by simpa using congrFun h 0) ?_, by norm_num⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
    norm_num
  obtain ⟨x₀, hx₀, ⟨x, hx, hx0⟩, hno⟩ := (decay_rate_certificate_and_converse
    (Or.inr ⟨inferInstance, fun _ _ => le_rfl⟩) (β := 1) (γ := 1/2) (α := 1) (by norm_num)
    (by norm_num)).2 hμ
  exact ⟨x₀, hx₀, x, hx, hx0, hno x hx hx0 ![1] (fun i => by fin_cases i; norm_num)⟩

end DomainsTest.Biology.Epidemiology.NetworkSISDecayCertificate
