/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The network actively controlled SIS model

`N` populations `j ∈ Fin N` have infected fractions `p_j` and perceived infection levels `p_{sj}`.
Infection spreads over a contact graph with a symmetric `0/1` adjacency matrix `A` (loops are
allowed, as in the one-population case `A = (1)`), and risk perception over a communication graph
with a `0/1` adjacency matrix `Â` whose in-degrees `d̂_j = ∑_k â_{jk}` are positive. With the
intrinsic transmission rate `β̄ > 0`, the recovery rates `δ_j > 0`, the perception time constant
`τ_s > 0` and the contact-response functions `α_j` with values in `[0, 1]` on `[0, 1]`,
`C¹` and with `α_j(0) ≠ 0`,

`ṗ_j = (1 - p_j) β̄ α_j(p_{sj}) ∑_k a_{jk} p_k - δ_j p_j`,
`τ_s ṗ_{sj} = -p_{sj} + (1 / d̂_j) ∑_k â_{jk} p_k`.

## Conventions

The functions `α_j` are asked to be `C¹` on all of `ℝ` (`Params.contDiff_α`): a `C¹` function on
`[0, 1]` has such an extension, and the stability statements of
`WantedExt.Biology.Epidemiology.ActiveControlNetworkSISWanted`, which concern the origin and
equilibria in the open cube other than the origin, do not depend on it. The ordinary differential
equation is on `(Fin N → ℝ) × (Fin N → ℝ)`, with the pair `(p, p_s)` as state, and its solutions
are the forward solutions of `MathlibExt.Analysis.ODE.IsForwardSolution`.

## Main definitions

* `Params N`: the parameters `A`, `Â`, `δ`, `α`, `τ_s` with their conditions;
* `Params.perceived`: the perceived infection level `Δ̂⁻¹ Â p`;
* `Params.field P β̄`: the vector field of the model with transmission rate `β̄`, and
  `Params.field_zero`: the origin is an equilibrium;
* `Params.contactMatrix`, `Params.recoveryMatrix`, `Params.betaStar`: `Ã = diag(α_j(0)) A`,
  `D = diag(δ_j)` and the threshold `β̄* = 1 / R₀(Ã, D)`, where `R₀(Ã, D) = ρ(Ã D⁻¹)` is the basic
  reproduction number of the next-generation matrix `Ã D⁻¹`
  (`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`);
* `Params.K₁`: the quadratic coefficient of the bifurcation, for right and left null vectors
  `v` and `w` of `-D + β̄* Ã`;
* `Params.IsUnstableInCube`: instability of the origin for initial states in the cube.

## References

* A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, *Active risk aversion in
  SIS epidemics on networks*, 2024 American Control Conference (ACC), IEEE, 2024, 4428–4433,
  doi:10.23919/acc60939.2024.10644997 (arXiv:2311.02204): Theorems IV.1 and IV.2 and
  Corollary IV.1.
-/

@[expose] public section

open Set Matrix MathlibExt.Analysis.ODE

namespace Domains.Biology.Epidemiology.ActiveControlNetworkSIS

/-- **Parameters of the network actively controlled SIS model.** The contact matrix `A` is
symmetric with entries `0` or `1`, the communication matrix `Â` has entries `0` or `1` and
positive row sums (in-degrees), the recovery rates `δ_j` and the perception time constant `τ_s`
are positive, and each contact-response function `α_j` is `C¹`, takes values in `[0, 1]` on
`[0, 1]` and does not vanish at `0`.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Section III (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
structure Params (N : ℕ) where
  /-- The adjacency matrix of the contact graph. -/
  A : Matrix (Fin N) (Fin N) ℝ
  /-- The adjacency matrix of the communication graph. -/
  Ahat : Matrix (Fin N) (Fin N) ℝ
  /-- The recovery rates. -/
  δ : Fin N → ℝ
  /-- The contact-response functions. -/
  α : Fin N → ℝ → ℝ
  /-- The perception time constant. -/
  τ : ℝ
  /-- The contact graph is undirected. -/
  isSymm_A : A.IsSymm
  /-- The contact graph is unweighted. -/
  zero_or_one_A : ∀ j k, A j k = 0 ∨ A j k = 1
  /-- The communication graph is unweighted. -/
  zero_or_one_Ahat : ∀ j k, Ahat j k = 0 ∨ Ahat j k = 1
  /-- Every population has a positive in-degree in the communication graph. -/
  inDegree_pos : ∀ j, 0 < ∑ k, Ahat j k
  /-- The recovery rates are positive. -/
  δ_pos : ∀ j, 0 < δ j
  /-- The perception time constant is positive. -/
  τ_pos : 0 < τ
  /-- The contact-response functions are `C¹`. -/
  contDiff_α : ∀ j, ContDiff ℝ 1 (α j)
  /-- The contact-response functions take values in `[0, 1]` on `[0, 1]`. -/
  α_mem : ∀ j x, x ∈ Icc (0 : ℝ) 1 → α j x ∈ Icc (0 : ℝ) 1
  /-- The contact-response functions do not vanish at `0`. -/
  α_zero_ne : ∀ j, α j 0 ≠ 0

namespace Params

variable {N : ℕ} (P : Params N)

/-- **The perceived infection level** `(Δ̂⁻¹ Â p)_j = (1 / d̂_j) ∑_k â_{jk} p_k`: the average of `p`
over the in-neighbours of `j` in the communication graph. -/
noncomputable def perceived (p : Fin N → ℝ) (j : Fin N) : ℝ :=
  (∑ k, P.Ahat j k * p k) / ∑ k, P.Ahat j k

/-- **The vector field of the network actSIS model** with intrinsic transmission rate `β̄`, on
the pair `(p, p_s)`: `ṗ_j = (1 - p_j) β̄ α_j(p_{sj}) ∑_k a_{jk} p_k - δ_j p_j` and
`ṗ_{sj} = (-p_{sj} + (1 / d̂_j) ∑_k â_{jk} p_k) / τ_s`.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Section III (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
noncomputable def field (β : ℝ) (x : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun j => (1 - x.1 j) * β * P.α j (x.2 j) * ∑ k, P.A j k * x.1 k - P.δ j * x.1 j,
    fun j => (-x.2 j + P.perceived x.1 j) / P.τ)

/-- The infection-free state `(0, 0)` is an equilibrium for every transmission rate. -/
theorem field_zero (β : ℝ) : P.field β 0 = 0 := by
  ext j <;> simp [field, perceived]

/-- **The contact matrix at the origin** `Ã = diag(α_1(0), …, α_N(0)) A`. -/
noncomputable def contactMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun j => P.α j 0) * P.A

/-- **The recovery matrix** `D = diag(δ_1, …, δ_N)`. -/
noncomputable def recoveryMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal P.δ

/-- **The threshold transmission rate** `β̄* = 1 / R₀(Ã, D)`, where `R₀(Ã, D) = ρ(Ã D⁻¹)` is the
basic reproduction number of the next-generation matrix `Ã D⁻¹`.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.2, part 1) (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
noncomputable def betaStar : ℝ :=
  1 / MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.contactMatrix P.recoveryMatrix

/-- **The quadratic coefficient `K₁` of the bifurcation**, for a right null vector `v` and a left
null vector `w` of `-D + β̄* Ã`:
`K₁ = ∑_i w_i ((Δ̂⁻¹ Â v)_i α_i'(0) (A v)_i - v_i α_i(0) (A v)_i)`, with `Δ̂ = diag(d̂_j)`.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Theorem IV.2 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204), where the second term is
printed with a factor `2` that the quadratic coefficient of the model does not have. -/
noncomputable def K₁ (v w : Fin N → ℝ) : ℝ :=
  ∑ i, w i * (P.perceived v i * deriv (P.α i) 0 * (P.A *ᵥ v) i - v i * P.α i 0 * (P.A *ᵥ v) i)

theorem betaStar_nonneg : 0 ≤ P.betaStar := by
  unfold betaStar MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  positivity

theorem α_zero_pos (i : Fin N) : 0 < P.α i 0 :=
  lt_of_le_of_ne (P.α_mem i 0 ⟨le_rfl, zero_le_one⟩).1 (P.α_zero_ne i).symm

theorem perceived_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin N) : 0 ≤ P.perceived v i := by
  unfold perceived
  refine div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hv k)) (P.inDegree_pos i).le
  rcases P.zero_or_one_Ahat i k with h | h <;> simp [h]

theorem mulVec_A_nonneg {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin N) : 0 ≤ (P.A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (hv k)
  rcases P.zero_or_one_A i k with h | h <;> simp [h]

/-- **A null vector of `-D + β̄* Ã`** satisfies `β̄* α_i(0) (A v)_i = δ_i v_i`. -/
theorem betaStar_mul_eq {v : Fin N → ℝ}
    (hv : (-P.recoveryMatrix + P.betaStar • P.contactMatrix) *ᵥ v = 0) (i : Fin N) :
    P.betaStar * (P.α i 0 * (P.A *ᵥ v) i) = P.δ i * v i := by
  have h1 : P.contactMatrix *ᵥ v = fun i => P.α i 0 * (P.A *ᵥ v) i := by
    unfold contactMatrix
    rw [← Matrix.mulVec_mulVec]
    ext i
    simp [Matrix.mulVec_diagonal]
  have h2 : P.recoveryMatrix *ᵥ v = fun i => P.δ i * v i := by
    unfold recoveryMatrix
    ext i
    simp [Matrix.mulVec_diagonal]
  have h := congrFun hv i
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, h1, h2] at h
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  linarith

/-- **A sign condition for `K₁`.** If there is at least one population and `α_j'(0) ≤ 0` for every
`j`, then `K₁ < 0` for every positive right null vector `v` of `-D + β̄* Ã` and every positive `w`
(in particular the positive left null vector `w*`): the first term of each summand is nonpositive,
and the second is negative because `β̄* α_i(0) (A v)_i = δ_i v_i > 0`.

Source: A. Bizyaeva, M. Ordorica Arango, Y. Zhou, S. Levin and N. E. Leonard, "Active risk
aversion in SIS epidemics on networks", 2024 American Control Conference, IEEE, 2024, 4428–4433,
Corollary IV.1 (doi:10.23919/acc60939.2024.10644997, arXiv:2311.02204). -/
theorem K₁_neg_of_deriv_α_nonpos [NeZero N] {v w : Fin N → ℝ} (hv0 : ∀ i, 0 < v i)
    (hw0 : ∀ i, 0 < w i)
    (hv : (-P.recoveryMatrix + P.betaStar • P.contactMatrix) *ᵥ v = 0)
    (hα : ∀ j, deriv (P.α j) 0 ≤ 0) : P.K₁ v w < 0 := by
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have hAv : 0 ≤ (P.A *ᵥ v) i := P.mulVec_A_nonneg (fun k => (hv0 k).le) i
  have hperc : 0 ≤ P.perceived v i := P.perceived_nonneg (fun k => (hv0 k).le) i
  have hpos : 0 < P.α i 0 * (P.A *ᵥ v) i := by
    by_contra hle
    have h1 := P.betaStar_mul_eq hv i
    have h2 : P.betaStar * (P.α i 0 * (P.A *ᵥ v) i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.betaStar_nonneg (not_lt.1 hle)
    have h3 : 0 < P.δ i * v i := mul_pos (P.δ_pos i) (hv0 i)
    linarith
  have hfirst : P.perceived v i * deriv (P.α i) 0 * (P.A *ᵥ v) i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hperc (hα i)) hAv
  have hsecond : 0 < v i * P.α i 0 * (P.A *ᵥ v) i := by
    rw [mul_assoc]
    exact mul_pos (hv0 i) hpos
  exact mul_neg_of_pos_of_neg (hw0 i) (by linarith)

/-- **The origin is unstable for initial states in the cube**: there is `ε > 0` such that, for
every `r > 0`, some forward solution starts in `[0, 1]^{2N}` within distance `r` of the origin
and reaches distance `ε` from it. -/
def IsUnstableInCube (f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) × (Fin N → ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∃ x : ℝ → (Fin N → ℝ) × (Fin N → ℝ),
    IsForwardSolution f x ∧ (∀ j, (x 0).1 j ∈ Icc (0 : ℝ) 1 ∧ (x 0).2 j ∈ Icc (0 : ℝ) 1) ∧
      ‖x 0‖ < r ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t‖

end Params

end Domains.Biology.Epidemiology.ActiveControlNetworkSIS
