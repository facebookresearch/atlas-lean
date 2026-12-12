/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Degree heterogeneity and disease-induced herd immunity in mean-field network SIR models

A population of `N` nodes is split into finitely many classes `i : ι`. A node of class `i` has
`deg i` links, and class `i` holds the fraction `P i` of the nodes, so `N_i = P_i N` nodes.
Classes may share a degree, so `P` describes any degree distribution with finite support. In the
degree-based mean-field SIR model with per-link transmission rate `τ` and recovery rate `γ`,

  `[S_k]' = -τ k [S_k] π_I`, `[I_k]' = τ k [S_k] π_I - γ [I_k]`, `[R_k]' = γ [I_k]`,
  `π_I = ∑_l l [I_l] / ∑_l l N_l`,

where `π_I` is the probability that a random link end is infected. Linearizing the infected
equations about a state with susceptible counts `S` and no infection gives the new-infection
matrix `F_{kl} = τ k S_k l / ∑_m m N_m` (`newInfectionMatrix`) and the transition matrix
`V = γ 1`. The reproduction number of that state is the spectral radius `ρ(F V⁻¹)` of the
next-generation matrix (`reproductionNumber`, through `NextGenerationMatrix.R0`); at `S = N` it
is the basic reproduction number `R₀`.

## Main results

* `reproductionNumber_eq`: `ρ(F V⁻¹) = τ ∑_k k² S_k / (γ ∑_k k N_k)`; at `S = N` this is
  `R₀ = τ ⟨k²⟩ / (γ ⟨k⟩)`.
* `reproductionNumber_eq_mul_div`: the residual reproduction number of the state `S` is
  `R₀ ∑_k k² S_k / ∑_k k² N_k`.
* `susceptible_eq_mul_pow`: along a solution of `[S_k]' = -β(t) k [S_k] π_I(t)`, where `β` may be
  `τ` times a time-dependent control factor, `[S_k](t) = [S_k](0) θ(t)^k` with
  `θ(t) = exp(-∫₀ᵗ β π_I)`.
* `herdImmunityLevel_le`: if `R₀ > 1` and the reproduction number of the state
  `[S_k] = N_k θ^k` equals `1` at some `θ ∈ (0, 1)`, then the fraction ever infected,
  `1 - ∑_k P(k) θ^k`, is at most `1 - 1 / R₀`, with equality exactly when all classes of
  positive mass have the same degree.

## References

* F. Di Lauro, L. Berthouze, M. D. Dorey et al., *The impact of contact structure and mixing on
  control measures and disease-induced herd immunity in epidemic models: a mean-field model
  perspective*, Bull. Math. Biol. 83 (2021), 117, Section 2.1, Eq. (2) (the degree-based
  mean-field model) and Eq. (6) (its `R₀`). The residual reproduction number and the comparison
  with `1 - 1 / R₀` are derived here.
-/

@[expose] public section

open Matrix Finset Real
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **New-infection matrix** of the degree-based mean-field SIR model linearized about the state
with susceptible counts `S` and no infection. An infected node of class `l` creates new
infections in class `k` at rate `F_{kl} = τ deg k S_k deg l / ∑_m deg m N_m`, where `τ` is the
per-link transmission rate and `N_m` the number of nodes of class `m`. -/
noncomputable def newInfectionMatrix (deg : ι → ℕ) (τ : ℝ) (N S : ι → ℝ) : Matrix ι ι ℝ :=
  fun k l => τ * deg k * S k * deg l / ∑ m, (deg m : ℝ) * N m

/-- **Reproduction number** of the state with susceptible counts `S` and no infection: the
spectral radius `ρ(F V⁻¹)` of the next-generation matrix, for the new-infection matrix
`F = newInfectionMatrix deg τ N S` and the transition matrix `V = γ 1` of recovery at rate `γ`.
At `S = N` it is the basic reproduction number `R₀`. -/
noncomputable def reproductionNumber (deg : ι → ℕ) (τ γ : ℝ) (N S : ι → ℝ) : ℝ :=
  R0 (newInfectionMatrix deg τ N S) (γ • 1)

/-- A nonzero complex eigenvalue of the rank-one matrix `a bᵀ` is `b ⬝ᵥ a`. -/
private theorem eq_dotProduct_of_mem_spectrum_vecMulVec {a b : ι → ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (vecMulVec a b)) (hz0 : z ≠ 0) : z = b ⬝ᵥ a := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨x, hx0, hx⟩ := hz
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, sub_eq_zero] at hx
  have hc : b ⬝ᵥ x ≠ 0 := by
    intro hc
    rw [hc, zero_smul, smul_eq_zero] at hx
    exact hx.elim hz0 hx0
  have h1 := congrArg (b ⬝ᵥ ·) hx
  simp only [dotProduct_smul, smul_eq_mul] at h1
  exact mul_right_cancel₀ hc (h1.trans (mul_comm _ _))

/-- `b ⬝ᵥ a` is an eigenvalue of the rank-one matrix `a bᵀ` when it is nonzero. -/
private theorem dotProduct_mem_spectrum_vecMulVec {a b : ι → ℂ} (h : b ⬝ᵥ a ≠ 0) :
    b ⬝ᵥ a ∈ spectrum ℂ (vecMulVec a b) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨a, fun ha => h (by simp [ha]), ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, sub_self]

omit [DecidableEq ι] in
/-- The spectral radius of the rank-one matrix `a bᵀ` is `‖b ⬝ᵥ a‖`. -/
private theorem spectralRadius_vecMulVec (a b : ι → ℂ) :
    spectralRadius ℂ (vecMulVec a b) = ‖b ⬝ᵥ a‖₊ := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
      rw [eq_dotProduct_of_mem_spectrum_vecMulVec (hz.resolve_right hz0) hz0]
  · rcases eq_or_ne (b ⬝ᵥ a) 0 with h | h
    · simp [h]
    · exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (vecMulVec a b)) => (‖k‖₊ : ℝ≥0∞))
        (b ⬝ᵥ a) (spectrum_subset_quasispectrum ℂ _ (dotProduct_mem_spectrum_vecMulVec h))

/-- **Reproduction number of a susceptible state.** For `τ ≥ 0`, `γ > 0` and nonnegative counts
`N` and `S`, the next-generation matrix `F V⁻¹` is the rank-one matrix with entries
`(τ deg k S_k / (γ ∑_m deg m N_m)) deg l`, so
`ρ(F V⁻¹) = τ ∑_k deg k² S_k / (γ ∑_k deg k N_k)`. At `S = N` this is
`R₀ = τ ⟨k²⟩ / (γ ⟨k⟩)` (Di Lauro et al. 2021, Eq. (6)); the formula for other `S` is derived
here. -/
theorem reproductionNumber_eq (deg : ι → ℕ) {τ γ : ℝ} (N S : ι → ℝ) (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (hN : ∀ i, 0 ≤ N i) (hS : ∀ i, 0 ≤ S i) :
    reproductionNumber deg τ γ N S =
      τ * (∑ k, (deg k : ℝ) ^ 2 * S k) / (γ * ∑ k, (deg k : ℝ) * N k) := by
  set D := ∑ m, (deg m : ℝ) * N m with hD
  have hinv : (γ • (1 : Matrix ι ι ℝ))⁻¹ = γ⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hγ.ne', one_smul]
  have hK : (newInfectionMatrix deg τ N S * (γ • 1)⁻¹).map (algebraMap ℝ ℂ) =
      vecMulVec (fun k => ((τ * deg k * S k / (γ * D) : ℝ) : ℂ))
        (fun l => ((deg l : ℝ) : ℂ)) := by
    ext k l
    rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.map_apply, vecMulVec_apply,
      Matrix.smul_apply, newInfectionMatrix, smul_eq_mul, Complex.coe_algebraMap,
      ← Complex.ofReal_mul]
    congr 1
    rw [← hD]
    ring
  have hreal : ∑ l, (deg l : ℝ) * (τ * deg l * S l / (γ * D)) =
      τ * (∑ k, (deg k : ℝ) ^ 2 * S k) / (γ * D) := by
    rw [Finset.mul_sum univ (fun k => (deg k : ℝ) ^ 2 * S k) τ, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hdot : (fun l => ((deg l : ℝ) : ℂ)) ⬝ᵥ (fun k => ((τ * deg k * S k / (γ * D) : ℝ) : ℂ)) =
      ((τ * (∑ k, (deg k : ℝ) ^ 2 * S k) / (γ * D) : ℝ) : ℂ) := by
    simp only [dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hreal]
  rw [reproductionNumber, R0, hK, spectralRadius_vecMulVec, hdot, ENNReal.coe_toReal,
    coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg]
  exact div_nonneg (mul_nonneg hτ (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hS k)))
    (mul_nonneg hγ.le (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hN k)))

/-- **Residual reproduction number.** For `τ ≥ 0`, `γ > 0` and nonnegative counts `N` and `S`,
the reproduction number of the state `S` is `R₀ ∑_k deg k² S_k / ∑_k deg k² N_k`, where `R₀` is
that of the fully susceptible state `S = N`. Derived here. -/
theorem reproductionNumber_eq_mul_div (deg : ι → ℕ) {τ γ : ℝ} (N S : ι → ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 < γ) (hN : ∀ i, 0 ≤ N i) (hS : ∀ i, 0 ≤ S i) :
    reproductionNumber deg τ γ N S = reproductionNumber deg τ γ N N *
      ((∑ k, (deg k : ℝ) ^ 2 * S k) / ∑ k, (deg k : ℝ) ^ 2 * N k) := by
  rw [reproductionNumber_eq deg N S hτ hγ hN hS, reproductionNumber_eq deg N N hτ hγ hN hN]
  by_cases hB : ∑ k, (deg k : ℝ) * N k = 0
  · simp [hB]
  have hA : ∑ k, (deg k : ℝ) ^ 2 * N k ≠ 0 := by
    intro hA
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hN k)] at hA
    refine hB (Finset.sum_eq_zero fun k hk => ?_)
    rcases mul_eq_zero.1 (hA k hk) with h | h
    · rw [pow_eq_zero_iff two_ne_zero] at h
      rw [h, zero_mul]
    · rw [h, mul_zero]
  field_simp

/-- **Susceptibles of degree `k` along the mean-field flow.** Let `β` be the per-link
transmission rate, possibly `τ` times a time-dependent control factor, and `p` the probability
that a random link end is infected, both continuous. If `S` solves the model's equation
`S' = -β(t) k S p(t)` for the susceptibles of degree `k`, then `S(t) = S(0) θ(t)^k` with
`θ(t) = exp(-∫₀ᵗ β p)`, the same `θ` for every degree. The equation is that of
Di Lauro et al. 2021, Eq. (2); its integration is derived here. -/
theorem susceptible_eq_mul_pow {β p S : ℝ → ℝ} {k : ℕ} (hβ : Continuous β) (hp : Continuous p)
    (hS : ∀ t, HasDerivAt S (-(β t * k * S t * p t)) t) (t : ℝ) :
    S t = S 0 * exp (-∫ s in (0 : ℝ)..t, β s * p s) ^ k := by
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, β s * p s) (β t * p t) t := fun t =>
    ((hβ.mul hp).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hg : ∀ t, HasDerivAt (fun t => S t * exp (k * ∫ s in (0 : ℝ)..t, β s * p s)) 0 t := by
    intro t
    convert (hS t).mul (((hI t).const_mul (k : ℝ)).exp) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) t 0
  simp only [intervalIntegral.integral_same, mul_zero, exp_zero, mul_one] at hconst
  rw [← exp_nat_mul, ← hconst, mul_assoc, ← exp_add]
  simp

omit [DecidableEq ι] in
/-- Weighted Chebyshev identity behind `herdImmunityLevel_le`: twice the covariance-type gap
`(∑ k² P)(∑ P θ^k) - ∑ k² P θ^k` is the double sum of `P_i P_j (k_i² - k_j²)(θ^{k_j} - θ^{k_i})`,
for weights summing to `1`. -/
private theorem two_mul_sub_eq_sum (deg : ι → ℕ) (P : ι → ℝ) (hP1 : ∑ i, P i = 1) (θ : ℝ) :
    2 * ((∑ i, (deg i : ℝ) ^ 2 * P i) * (∑ i, P i * θ ^ deg i) -
        ∑ i, (deg i : ℝ) ^ 2 * (P i * θ ^ deg i)) =
      ∑ i, ∑ j, P i * P j * (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) := by
  have h : ∀ i j, P i * P j * (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) =
      (deg i : ℝ) ^ 2 * P i * (P j * θ ^ deg j) - (deg i : ℝ) ^ 2 * (P i * θ ^ deg i) * P j -
        P i * ((deg j : ℝ) ^ 2 * (P j * θ ^ deg j)) +
          P i * θ ^ deg i * ((deg j : ℝ) ^ 2 * P j) := by
    intro i j
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hP1]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Each term of the double sum in `two_mul_sub_eq_sum` is nonnegative, since `k ↦ k²` is
monotone and `k ↦ θ^k` is antitone for `0 ≤ θ ≤ 1`. -/
private theorem term_nonneg (deg : ι → ℕ) {P : ι → ℝ} (hP : ∀ i, 0 ≤ P i) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i j : ι) :
    0 ≤ P i * P j * (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) := by
  refine mul_nonneg (mul_nonneg (hP i) (hP j)) ?_
  rcases le_total (deg i) (deg j) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h) 2))
      (sub_nonpos.2 (pow_le_pow_of_le_one hθ0 hθ1 h))
  · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 h) 2))
      (sub_nonneg.2 (pow_le_pow_of_le_one hθ0 hθ1 h))

/-- **Degree heterogeneity and the disease-induced herd immunity level** (Di Lauro et al. 2021,
degree-based mean-field model). Let `P` be the fractions of the classes, with degrees `deg`, of a
population of `N > 0` nodes, so that class `i` has `N_i = P_i N` nodes, and let `τ, γ > 0`. Let
`R₀` be the reproduction number of the fully susceptible state and suppose `R₀ > 1`. If the
reproduction number of the state with susceptible counts `[S_i] = N_i θ^{deg i}`, the form the
model gives along an epidemic from a fully susceptible population (`susceptible_eq_mul_pow`),
equals `1` at some `θ ∈ (0, 1)`, then the fraction of the population ever infected at that state
satisfies `1 - ∑_i P_i θ^{deg i} ≤ 1 - 1 / R₀`, with equality exactly when all classes of positive
mass have the same degree. Derived here, from Chebyshev's sum inequality; the source computes
this herd immunity level numerically. -/
theorem herdImmunityLevel_le (deg : ι → ℕ) (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hP1 : ∑ i, P i = 1) {N τ γ θ : ℝ} (hN : 0 < N) (hτ : 0 < τ) (hγ : 0 < γ)
    (hR₀ : 1 < reproductionNumber deg τ γ (fun i => P i * N) (fun i => P i * N))
    (hθ : θ ∈ Set.Ioo 0 1)
    (hθR : reproductionNumber deg τ γ (fun i => P i * N) (fun i => P i * N * θ ^ deg i) = 1) :
    1 - ∑ i, P i * θ ^ deg i ≤
        1 - 1 / reproductionNumber deg τ γ (fun i => P i * N) (fun i => P i * N) ∧
      (1 - ∑ i, P i * θ ^ deg i =
          1 - 1 / reproductionNumber deg τ γ (fun i => P i * N) (fun i => P i * N) ↔
        ∀ i j, P i ≠ 0 → P j ≠ 0 → deg i = deg j) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hPN : ∀ i, 0 ≤ P i * N := fun i => mul_nonneg (hP i) hN.le
  have hPNθ : ∀ i, 0 ≤ P i * N * θ ^ deg i := fun i => mul_nonneg (hPN i) (pow_nonneg hθ0.le _)
  rw [reproductionNumber_eq deg _ _ hτ.le hγ hPN hPN] at hR₀ ⊢
  rw [reproductionNumber_eq deg _ _ hτ.le hγ hPN hPNθ] at hθR
  set A := ∑ i, (deg i : ℝ) ^ 2 * P i with hA
  set B := ∑ i, (deg i : ℝ) * P i with hB
  set C := ∑ i, (deg i : ℝ) ^ 2 * (P i * θ ^ deg i) with hC
  set E := ∑ i, P i * θ ^ deg i with hE
  have hAN : ∑ k, (deg k : ℝ) ^ 2 * (P k * N) = A * N := by
    rw [hA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hBN : ∑ k, (deg k : ℝ) * (P k * N) = B * N := by
    rw [hB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hCN : ∑ k, (deg k : ℝ) ^ 2 * (P k * N * θ ^ deg k) = C * N := by
    rw [hC, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hAN, hBN] at hR₀ ⊢
  rw [hCN, hBN] at hθR
  have hden : γ * (B * N) ≠ 0 := by
    intro h
    rw [h, div_zero] at hR₀
    exact absurd hR₀ (by norm_num)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hP i)
  have hdenpos : 0 < γ * (B * N) :=
    lt_of_le_of_ne (mul_nonneg hγ.le (mul_nonneg hB0 hN.le)) (Ne.symm hden)
  have hApos : 0 < A := by
    have h := (one_lt_div hdenpos).1 hR₀
    have : 0 < τ * (A * N) := hdenpos.trans h
    exact pos_of_mul_pos_left (pos_of_mul_pos_right this hτ.le) hN.le
  have hθR' : τ * (C * N) = γ * (B * N) := (div_eq_one_iff_eq hden).1 hθR
  have hkey : 1 / (τ * (A * N) / (γ * (B * N))) = C / A := by
    rw [one_div_div, ← hθR']
    field_simp
  rw [hkey]
  have hcheb := two_mul_sub_eq_sum deg P hP1 θ
  rw [← hA, ← hC, ← hE] at hcheb
  have hT := term_nonneg deg hP hθ0.le hθ1.le
  have hsum_nonneg : 0 ≤ ∑ i, ∑ j, P i * P j *
      (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hT i j
  have hCE : C / A ≤ E := by
    rw [div_le_iff₀ hApos]
    linarith
  refine ⟨by linarith, ⟨fun heq i j hi hj => ?_, fun hdeg => ?_⟩⟩
  · have hEq : E = C / A := by linarith
    have h0 : ∑ i, ∑ j, P i * P j *
        (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) = 0 := by
      rw [← hcheb, hEq]
      field_simp
      ring
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hT i j] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hT i j).1 (h0 i (mem_univ _)) j
      (mem_univ _)
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (mul_ne_zero hi hj)
    · rcases mul_eq_zero.1 h with h | h
      · exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 (sub_eq_zero.1 h)
      · exact ((pow_right_strictAnti₀ hθ0 hθ1).injective (sub_eq_zero.1 h)).symm
  · have h0 : ∑ i, ∑ j, P i * P j *
        (((deg i : ℝ) ^ 2 - (deg j : ℝ) ^ 2) * (θ ^ deg j - θ ^ deg i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : P i = 0
      · simp [hi]
      by_cases hj : P j = 0
      · simp [hj]
      simp [hdeg i j hi hj]
    have hEq : E = C / A := by
      rw [eq_div_iff hApos.ne']
      linarith
    rw [hEq]

end Domains.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity
