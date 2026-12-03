/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLM
public import MathlibExt.Probability.RegularExponentialFamily

/-!
# GCATE estimation in a confounded exponential-family GLM

From `n` samples with design `X ∈ ℝ^(n×d)` and responses `Y ∈ ℝ^(n×p)` whose natural parameters are
`Θ = X Bᵀ + Z Γᵀ`, the GCATE algorithm of Du, Wasserman and Roeder estimates the direct effects `B`
in three steps: (1) a joint maximum likelihood fit `Θ̂₀ = X F̂ᵀ + Ŵ₀ Γ̂₀ᵀ` under `P_X W = 0`;
(2) the latent coefficients `Γ̂ = √p V Σ^(1/2)` from a condensed singular value decomposition
`Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ`; (3) an `ℓ¹`-penalized likelihood fit in `(B, Z)` under `P_Γ̂ B = 0`.
All fits keep the natural parameters in the bounded set `R_C`.

## Main definitions

* `naturalParamMatrix`, `negLogLik`: `Θ = X Bᵀ + Z Γᵀ` and the negative log-likelihood (2.3).
* `boundedDomain`: the bounded parameter set `R_C`.
* `IsJointMLEFeasible`, `IsJointMLE`: step 1, problem (3.4).
* `IsCondensedSVD`, `latentFactorEstimate`, `latentCoefEstimate`: step 2.
* `penalizedNegLogLik`, `IsDirectEffectFeasible`, `IsDirectEffectEstimate`: step 3, problem (3.5).

## Main results

* `convexOn_negLogLik`, `convexOn_penalizedNegLogLik`: the likelihood is convex in `Θ`, and the
  objective of step 3 is jointly convex in `(B, Z)` for fixed `Γ̂`.
* `latentFactorEstimate_mul_transpose`: `Ŵ Γ̂ᵀ = Ŵ₀ Γ̂₀ᵀ`.
* `boundedDomain_eq_Icc_of_domain_eq_univ`, `boundedDomain_eq_Icc_of_domain_eq_Iio`:
  `R_C = [-C, C]` and `R_C = [-C, -1/C]`.

The error bounds of steps 1 and 2 (Theorems 2 and 3 of the source) are wanted statements in
`WantedExt/Biology/Omics/ConfoundedGLMErrorBoundsWanted.lean`, over the sampling model of
`Domains/Biology/Omics/ConfoundedGLMSample.lean`.

## Implementation notes

The estimators are specified by the optimization problems they solve, not by an algorithm:
`IsJointMLE` and `IsDirectEffectEstimate` say that a point is a global minimizer over the feasible
set. `P_A = A (Aᵀ A)⁻¹ Aᵀ` is `Matrix.colSpaceProj`, which is `0` when `Aᵀ A` is singular.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Sections 2.2 and 3, Algorithm 1.
-/

@[expose] public section

namespace Domains.Biology.Omics.ConfoundedGLM

open Matrix MeasureTheory Finset
open MathlibExt.Probability

/-! ### Samples and the GCATE estimator -/

section Estimation

variable {n p d r : ℕ}

/-- **Natural parameters of a sample.** For `n` samples with design matrix `X ∈ ℝ^(n×d)` (rows
`x_i`) and confounder matrix `Z ∈ ℝ^(n×r)` (rows `z_i`), `Θ = X Bᵀ + Z Γᵀ ∈ ℝ^(n×p)`; its row `i` is
`B x_i + Γ z_i` (`naturalParamMatrix_apply`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.2. -/
def naturalParamMatrix (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  X * Bᵀ + Z * Γᵀ

theorem naturalParamMatrix_apply (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ) (i : Fin n) (j : Fin p) :
    naturalParamMatrix X B Z Γ i j = naturalParam B Γ (X i) (Z i) j := by
  simp [naturalParamMatrix, naturalParam, Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- **Negative log-likelihood.** For a regular exponential family with log-partition function `A`,
responses `Y ∈ ℝ^(n×p)` and natural parameters `Θ ∈ ℝ^(n×p)`,
`L(Θ) = -(1/n) ∑_(i,j) (y_ij θ_ij - A(θ_ij))`, the negative log-likelihood without the terms
`log h(y_ij)`. With no samples (`n = 0`) the sum is empty and `L = 0`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.2, equation (2.3). -/
noncomputable def negLogLik (F : RegularExpFamily) (Y Θ : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i, ∑ j, F.logLik (Y i j) (Θ i j)

private theorem convexOn_finsetSum {ι E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (t : Finset ι) (f : ι → E → ℝ) (h : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x => ∑ i ∈ t, f i x) := by
  induction t using Finset.cons_induction with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | cons a t ha ih =>
    simp only [sum_cons]
    exact (h a (mem_cons_self a t)).add (ih fun i hi => h i (mem_cons_of_mem hi))

theorem convex_setOf_forall_mem_domain (F : RegularExpFamily) :
    Convex ℝ {Θ : Matrix (Fin n) (Fin p) ℝ | ∀ i j, Θ i j ∈ F.domain} := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab i j
  simpa using F.convex_domain (h₁ i j) (h₂ i j) ha hb hab

/-- **Convexity of the negative log-likelihood.** `L` is convex in `Θ` on the set of matrices whose
entries all lie in the natural parameter domain.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3 and Appendix F.2. -/
theorem convexOn_negLogLik (F : RegularExpFamily) (Y : Matrix (Fin n) (Fin p) ℝ) :
    ConvexOn ℝ {Θ : Matrix (Fin n) (Fin p) ℝ | ∀ i j, Θ i j ∈ F.domain} (negLogLik F Y) := by
  have hs := convex_setOf_forall_mem_domain (n := n) (p := p) F
  have hterm : ∀ i j, ConvexOn ℝ {Θ : Matrix (Fin n) (Fin p) ℝ | ∀ i j, Θ i j ∈ F.domain}
      (fun Θ => -F.logLik (Y i j) (Θ i j)) := fun i j =>
    ((F.strictConcaveOn_logLik (Y i j)).neg.convexOn.comp_linearMap
      (entryLinearMap ℝ ℝ i j)).subset (fun Θ hΘ => hΘ i j) hs
  have hsum := convexOn_finsetSum hs univ _ fun i _ =>
    convexOn_finsetSum hs univ _ fun j _ => hterm i j
  refine (hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))).congr fun Θ _ => ?_
  simp [negLogLik, sum_neg_distrib, mul_neg]

/-- **Bounded parameter set `R_C`.** For `C > 0`, the natural parameters `θ` in the domain `R` of
the family with `|θ| ≤ C` whose distance to every point outside `R` is at least `1/C`. For the
Gaussian, binomial and Poisson families (`R = ℝ`) this is `[-C, C]`
(`boundedDomain_eq_Icc_of_domain_eq_univ`), and for the negative binomial family
(`R = (-∞, 0)`) it is `[-C, -1/C]` (`boundedDomain_eq_Icc_of_domain_eq_Iio`), the two cases that
the source defines.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, before Assumption 1. -/
def boundedDomain (F : RegularExpFamily) (C : ℝ) : Set ℝ :=
  {θ | θ ∈ F.domain ∧ |θ| ≤ C ∧ ∀ b ∉ F.domain, C⁻¹ ≤ |θ - b|}

/-- **`R_C` for a family on the whole line.** If the natural parameter domain is `ℝ`, as for the
Gaussian, binomial and Poisson families, then `R_C = [-C, C]`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, before Assumption 1. -/
theorem boundedDomain_eq_Icc_of_domain_eq_univ {F : RegularExpFamily}
    (hF : F.domain = Set.univ) (C : ℝ) : boundedDomain F C = Set.Icc (-C) C := by
  ext θ
  simp [boundedDomain, hF, abs_le]

/-- **`R_C` for a family on the negative half-line.** If the natural parameter domain is
`(-∞, 0)`, as for the negative binomial family, and `C > 0`, then `R_C = [-C, -1/C]` (empty when
`C < 1`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, before Assumption 1. -/
theorem boundedDomain_eq_Icc_of_domain_eq_Iio {F : RegularExpFamily}
    (hF : F.domain = Set.Iio 0) {C : ℝ} (hC : 0 < C) :
    boundedDomain F C = Set.Icc (-C) (-C⁻¹) := by
  have hCi : 0 < C⁻¹ := inv_pos.mpr hC
  ext θ
  simp only [boundedDomain, hF, Set.mem_ofPred_eq, Set.mem_Iio, not_lt, Set.mem_Icc]
  constructor
  · rintro ⟨hθ, habs, hb⟩
    have h0 := hb 0 le_rfl
    rw [sub_zero, abs_of_neg hθ] at h0
    exact ⟨(abs_le.mp habs).1, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hθ : θ < 0 := by linarith
    refine ⟨hθ, abs_le.mpr ⟨h1, by linarith⟩, fun b hb => ?_⟩
    rw [abs_of_neg (by linarith : θ - b < 0)]
    linarith

/-- **Feasible set of the joint maximum likelihood problem.** For the design `X`, a triple
`(F, W, Γ)` with `F ∈ ℝ^(p×d)`, `W ∈ ℝ^(n×r)` and `Γ ∈ ℝ^(p×r)` is feasible when every entry of
`X Fᵀ + W Γᵀ` lies in `R_C` (`boundedDomain`) and `P_X W = 0`, where `P_X = X (Xᵀ X)⁻¹ Xᵀ`
(`Matrix.colSpaceProj`). When `Xᵀ X` is singular, `P_X = 0` and the second condition is vacuous.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, problem (3.4). -/
def IsJointMLEFeasible (F : RegularExpFamily) (C : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (Fh : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin n) (Fin r) ℝ)
    (G : Matrix (Fin p) (Fin r) ℝ) : Prop :=
  (∀ i j, naturalParamMatrix X Fh W G i j ∈ boundedDomain F C) ∧ colSpaceProj X * W = 0

/-- **Step 1 of GCATE: joint maximum likelihood.** `(F̂, Ŵ₀, Γ̂₀)` is a feasible triple
(`IsJointMLEFeasible`) that minimizes the negative log-likelihood `L(X Fᵀ + W Γᵀ)` of the responses
`Y` over all feasible triples; `Θ̂₀ = X F̂ᵀ + Ŵ₀ Γ̂₀ᵀ` is the initial estimate of the natural
parameters.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Algorithm 1, step 1, problem (3.4). -/
def IsJointMLE (F : RegularExpFamily) (C : ℝ) (Y : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Fh : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin n) (Fin r) ℝ)
    (G : Matrix (Fin p) (Fin r) ℝ) : Prop :=
  IsJointMLEFeasible F C X Fh W G ∧
    ∀ (Fh' : Matrix (Fin p) (Fin d) ℝ) (W' : Matrix (Fin n) (Fin r) ℝ)
      (G' : Matrix (Fin p) (Fin r) ℝ), IsJointMLEFeasible F C X Fh' W' G' →
      negLogLik F Y (naturalParamMatrix X Fh W G) ≤ negLogLik F Y (naturalParamMatrix X Fh' W' G')

/-- **Condensed singular value decomposition.** `E = √(n p) U diag(σ) Vᵀ` with `Uᵀ U = I_r`,
`Vᵀ V = I_r` and `σ ≥ 0`: the decomposition `E / √(n p) = U Σ Vᵀ` of the latent component in step 2
of GCATE. The singular values need not be ordered.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Algorithm 1, step 2. -/
def IsCondensedSVD (E : Matrix (Fin n) (Fin p) ℝ) (U : Matrix (Fin n) (Fin r) ℝ)
    (σ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ k, 0 ≤ σ k) ∧ E = √((n : ℝ) * p) • (U * diagonal σ * Vᵀ)

/-- **Step 2 of GCATE: latent factors.** `Ŵ = √n U Σ^(1/2)` for a condensed singular value
decomposition `Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ` (`IsCondensedSVD`), with `Σ = diag(σ)`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Algorithm 1, step 2. -/
noncomputable def latentFactorEstimate (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  √(n : ℝ) • (U * diagonal fun k => √(σ k))

/-- **Step 2 of GCATE: latent coefficients.** `Γ̂ = √p V Σ^(1/2)` for a condensed singular value
decomposition `Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ` (`IsCondensedSVD`), with `Σ = diag(σ)`. Its column space
estimates that of the true loadings.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Algorithm 1, step 2. -/
noncomputable def latentCoefEstimate (V : Matrix (Fin p) (Fin r) ℝ) (σ : Fin r → ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  √(p : ℝ) • (V * diagonal fun k => √(σ k))

private theorem diagonal_sqrt_mul_self {σ : Fin r → ℝ} (hσ : ∀ k, 0 ≤ σ k) :
    (diagonal fun k => √(σ k)) * diagonal (fun k => √(σ k)) = diagonal σ := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext k
  exact Real.mul_self_sqrt (hσ k)

/-- **Step 2 keeps the latent component.** For a condensed singular value decomposition of `E`,
the latent factors and coefficients of step 2 satisfy `Ŵ Γ̂ᵀ = E`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Appendix C.1. -/
theorem latentFactorEstimate_mul_transpose {E : Matrix (Fin n) (Fin p) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin p) (Fin r) ℝ}
    (h : IsCondensedSVD E U σ V) :
    latentFactorEstimate U σ * (latentCoefEstimate V σ)ᵀ = E := by
  obtain ⟨-, -, hσ, hE⟩ := h
  rw [hE, latentFactorEstimate, latentCoefEstimate, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Real.sqrt_mul (Nat.cast_nonneg _), transpose_mul,
    diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_sqrt_mul_self hσ, ← Matrix.mul_assoc]

/-- **Normalization of the latent coefficients.** If `Vᵀ V = I_r` and `σ ≥ 0`, then
`Γ̂ᵀ Γ̂ = p diag(σ)`: `Γ̂ᵀ Γ̂ / p` is diagonal, as the constraint of problem (3.6) requires.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3.2, problem (3.6). -/
theorem transpose_mul_latentCoefEstimate {V : Matrix (Fin p) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k) :
    (latentCoefEstimate V σ)ᵀ * latentCoefEstimate V σ = (p : ℝ) • diagonal σ := by
  rw [latentCoefEstimate, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _), transpose_mul,
    diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
    diagonal_sqrt_mul_self hσ]

/-- **Normalization of the latent factors.** If `Uᵀ U = I_r` and `σ ≥ 0`, then
`Ŵᵀ Ŵ = n diag(σ)`, so that `Ŵᵀ Ŵ / n = Γ̂ᵀ Γ̂ / p` is diagonal, as the constraint of problem (3.6)
requires.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3.2, problem (3.6). -/
theorem transpose_mul_latentFactorEstimate {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hσ : ∀ k, 0 ≤ σ k) :
    (latentFactorEstimate U σ)ᵀ * latentFactorEstimate U σ = (n : ℝ) • diagonal σ := by
  rw [latentFactorEstimate, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _), transpose_mul,
    diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
    diagonal_sqrt_mul_self hσ]

/-- **Objective of the direct-effect problem.** `L(X Bᵀ + Z Γ̂ᵀ) + λ ‖B‖_(1,1)` for estimated
loadings `Γ̂` and a penalty level `λ`, where `‖B‖_(1,1) = ∑_(j,ℓ) |B_jℓ|`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, problem (3.5). -/
noncomputable def penalizedNegLogLik (F : RegularExpFamily) (Y : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Γh : Matrix (Fin p) (Fin r) ℝ) (lam : ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (Z : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  negLogLik F Y (naturalParamMatrix X B Z Γh) + lam * ∑ j, ∑ l, |B j l|

/-- **Feasible set of the direct-effect problem.** `(B, Z)` with `B ∈ ℝ^(p×d)` and `Z ∈ ℝ^(n×r)` is
feasible when every entry of `X Bᵀ + Z Γ̂ᵀ` lies in `R_C` (`boundedDomain`) and `P_Γ̂ B = 0`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, problem (3.5). -/
def IsDirectEffectFeasible (F : RegularExpFamily) (C : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (Γh : Matrix (Fin p) (Fin r) ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ i j, naturalParamMatrix X B Z Γh i j ∈ boundedDomain F C) ∧ colSpaceProj Γh * B = 0

/-- **Step 3 of GCATE: direct effects and latent factors.** `(B̂, Ẑ)` is a feasible pair
(`IsDirectEffectFeasible`) that minimizes the penalized objective `penalizedNegLogLik` over all
feasible pairs, with the latent coefficients `Γ̂` of step 2 and a penalty level `λ`. The latent
factors `Z` form an `n × r` matrix, as in (3.3).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, Algorithm 1, step 3, problem (3.5). -/
def IsDirectEffectEstimate (F : RegularExpFamily) (C : ℝ) (Y : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Γh : Matrix (Fin p) (Fin r) ℝ) (lam : ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (Z : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  IsDirectEffectFeasible F C X Γh B Z ∧
    ∀ (B' : Matrix (Fin p) (Fin d) ℝ) (Z' : Matrix (Fin n) (Fin r) ℝ),
      IsDirectEffectFeasible F C X Γh B' Z' →
      penalizedNegLogLik F Y X Γh lam B Z ≤ penalizedNegLogLik F Y X Γh lam B' Z'

/-- **Convexity of the direct-effect problem.** For `λ ≥ 0` and fixed loadings `Γ̂`, the objective
of the direct-effect problem is jointly convex in `(B, Z)` on the set where every entry of
`X Bᵀ + Z Γ̂ᵀ` lies in the natural parameter domain.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3, the discussion of (3.3). -/
theorem convexOn_penalizedNegLogLik (F : RegularExpFamily) (Y : Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Γh : Matrix (Fin p) (Fin r) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ {BZ : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ |
        ∀ i j, naturalParamMatrix X BZ.1 BZ.2 Γh i j ∈ F.domain}
      (fun BZ => penalizedNegLogLik F Y X Γh lam BZ.1 BZ.2) := by
  let L : (Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    { toFun := fun BZ => naturalParamMatrix X BZ.1 BZ.2 Γh
      map_add' := fun BZ BZ' => by
        simp only [naturalParamMatrix, Prod.fst_add, Prod.snd_add, transpose_add,
          Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c BZ => by
        simp only [naturalParamMatrix, Prod.smul_fst, Prod.smul_snd, transpose_smul,
          Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have h1 : ConvexOn ℝ {BZ : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ |
      ∀ i j, naturalParamMatrix X BZ.1 BZ.2 Γh i j ∈ F.domain}
      (fun BZ => negLogLik F Y (naturalParamMatrix X BZ.1 BZ.2 Γh)) :=
    (convexOn_negLogLik F Y).comp_linearMap L
  have hs : Convex ℝ {BZ : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ |
      ∀ i j, naturalParamMatrix X BZ.1 BZ.2 Γh i j ∈ F.domain} := h1.1
  have habs : ∀ j l, ConvexOn ℝ {BZ : Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ |
      ∀ i j, naturalParamMatrix X BZ.1 BZ.2 Γh i j ∈ F.domain} (fun BZ => |BZ.1 j l|) :=
    fun j l => by
      let e : (Matrix (Fin p) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun BZ => BZ.1 j l
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have := ((convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_linearMap
        e).subset (fun _ _ => trivial) hs
      exact this.congr fun BZ _ => by simp only [Function.comp_apply, Real.norm_eq_abs]; rfl
  have h2 := (convexOn_finsetSum hs univ _ fun j _ =>
    convexOn_finsetSum hs univ _ fun l _ => habs j l).smul hlam
  exact h1.add h2

end Estimation

end Domains.Biology.Omics.ConfoundedGLM
