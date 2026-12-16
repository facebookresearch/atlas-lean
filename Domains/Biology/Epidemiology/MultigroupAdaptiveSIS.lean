/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Reproduction number and equilibria of the multigroup adaptive NIMFA model

The multigroup adaptive N-intertwined mean-field approximation (aNIMFA) of Achterberg, Sensi and
Sottile couples SIS dynamics in `n` communities of equal size to adaptive link densities. With
`y_i ∈ [0, 1]` the prevalence in community `i` and `z_ij ∈ [0, 1]` the density of active links
from community `j` to community `i`, it reads (`Params.prevalenceRate`, `Params.linkRate`)

  `ẏ_i = -δ_i y_i + (1 - y_i) ∑_j β_ij y_j z_ij`,
  `ż_ij = -ζ_ij z_ij f^br_ij(y_i, y_j, ȳ) + ξ_ij (1 - z_ij) f^cr_ij(y_i, y_j, ȳ)`,
  `ȳ = (1/n) ∑_j y_j`,

with nonnegative curing rates `δ_i`, nonnegative infection rates `β_ij` forming an irreducible
matrix, nonnegative link-breaking and link-creation rates `ζ_ij, ξ_ij`, and awareness functions
`f^br_ij`, `f^cr_ij` nonnegative on `[0, 1]³`. This formalization assumes moreover `δ_i > 0`,
`ζ_ij, ξ_ij > 0` and `ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0` (`Params`). At zero prevalence the
link densities are `z^DFE_ij = ξ_ij f^cr_ij(0) / (ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0))`
(`Params.zDFE`), the next-generation matrix is `F = (β_ij z^DFE_ij / δ_i)`
(`Params.nextGenMatrix`), and `R₀` is the next-generation number `ρ(M V⁻¹)` of
`Domains.Biology.Epidemiology.NextGenerationMatrix` with `M_ij = β_ij z^DFE_ij` and
`V = diag(δ_i)` (`Params.R0`).

A solution (`Params.IsSolution`) is a trajectory in the feasible region `[0, 1]^{n + n²}`,
differentiable at every `t > 0` and right-differentiable at `0`, with derivative given by the model;
an equilibrium (`Params.IsEquilibrium`) is a feasible state at which every right-hand side
vanishes.

## Main result

`reproductionNumber_and_equilibria`, for at least one community:

* the equilibria with zero prevalence are exactly `(0, z^DFE)` (`Params.isEquilibrium_zero_iff`);
* `R₀ = ρ(F)` (`Params.R0_eq_spectralRadius`); with fully homogeneous parameters,
  `R₀ = n (β / δ) ξ f^cr(0) / (ζ f^br(0) + ξ f^cr(0))` (`Params.R0_homogeneous`);
* if `f^br_ij(0) = 0` for all `i, j`, then every `z^DFE_ij = 1` and `R₀ = ρ((β_ij / δ_i))`, the
  reproduction number of NIMFA on the static network (`Params.zDFE_eq_one_of_fbr_zero`,
  `Params.nextGenMatrix_of_fbr_zero`);
* if every `f^br_ij` is non-decreasing and every `f^cr_ij` non-increasing on `[0, 1]³`, both
  continuous at `0` within `[0, 1]³`, and `R₀ < 1`, the disease-free equilibrium is Lyapunov
  stable and attracts every solution (`Params.isStableDFE_and_isGloballyAttractingDFE`);
* if `R₀ > 1` and every `f^br_ij` and every `f^cr_ij` is twice continuously differentiable on
  `[0, 1]³`, the disease-free equilibrium is not Lyapunov stable.

Not part of that statement, each a declaration of its own:

* `Params.nextGenMatrix_of_fbr_zero` (stated in the source's Section 3.3): if `f^br_ij(0) = 0` for
  all `i, j`, then `F = (β_ij / δ_i)`;
* `Params.prevalenceRate_one` (derived here): with every link density `1` the prevalence equations
  are the static NIMFA (Lajmanovich–Yorke) system `LevinsNetwork.field β δ`;
* `Params.exists_escape` (derived here): if `R₀ > 1`, there is `ε > 0` such that every solution
  with every initial prevalence positive leaves the `ε`-neighbourhood of the disease-free
  equilibrium;
* `Params.not_isStableDFE` (derived here): if `R₀ > 1` and every feasible state starts a
  solution, the disease-free equilibrium is not Lyapunov stable;
* `Params.exists_endemic_of_sum` (derived here): if the awareness functions are continuous on
  `[0, 1]³`, every `f^cr_ij` is positive there, and the minimum row sum or the minimum column sum
  of `F` exceeds `1`, then there is an equilibrium with every prevalence positive. The source's
  Theorem 5 states this without continuity and positive link creation, which is false (see the
  test file);
* `Params.exists_endemic_of_one_lt_R0` (derived here): the same conclusion with `R₀ > 1` in place
  of the sum condition, the source's Conjecture 6 under continuity and positive link creation; as
  stated, the conjecture fails (see the test file).

## Implementation

Below the threshold, `diag(δ) - Mᵀ` is a nonsingular M-matrix and `u = (diag(δ) - Mᵀ)⁻¹ 𝟙 > 0`
gives the Lyapunov function `∑_i u_i y_i`, which decays while every `z_ij ≤ z^DFE_ij + η`, for
small `η > 0`;
monotone awareness gives `ż_ij ≤ -(ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0)) (z_ij - z^DFE_ij)`.
Above the threshold, the moduli of an eigenvector of `(M V⁻¹)ᵀ` for an eigenvalue of modulus
`q > 1` give `w ≥ 0`, `w ≠ 0`, with `wᵀ M ≥ q (w ⊙ δ)ᵀ`, and `∑_i w_i y_i` grows exponentially
while the solution stays near the disease-free equilibrium. For the endemic equilibrium, positive
link creation makes `M` irreducible, and its Perron–Frobenius vector `w > 0` with
`wᵀ M = r (w ⊙ δ)ᵀ`, `r ≥ R₀` (`LevinsNetwork.exists_perron_left`), cuts the feasible box by
`∑_i w_i y_i ≥ ε`; for small `h > 0` the map `y ↦ y + h G(y)`, with `G` the prevalence field at
the equilibrium link densities, maps that compact convex set into itself, and Brouwer's theorem
(`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`) gives a zero of `G`.

## References

* M. A. Achterberg, M. Sensi and S. Sottile, *A minimal model for multigroup adaptive SIS
  epidemics*, Chaos 35 (2025) 033127, https://doi.org/10.1063/5.0246228; numbering of
  arXiv:2407.17639v3: Section 2, Eq. (2) (the model); Section 3, the disease-free equilibrium,
  Eqs. (3)–(4) (`R₀` and `F`), Theorem 2, Corollary 4, Theorem 5 and Conjecture 6.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Real Filter Set Matrix
open scoped Topology ENNReal NNReal

namespace Domains.Biology.Epidemiology.MultigroupAdaptiveSIS

open MathlibExt.Biology.Epidemiology MathlibExt.Biology.Ecology

/-- **Parameters of the multigroup adaptive NIMFA model** for communities of equal size indexed
by `ι`: curing rates `δ_i > 0`; infection rates `β_ij` from community `j` to community `i`,
forming an irreducible matrix (`Matrix.IsIrreducible`: every `β_ij ≥ 0`, and for all `i, j` there
is a chain `i = k₀, …, k_m = j` with `m ≥ 1` and every `β_{k_l k_{l+1}} > 0`); link-breaking rates
`ζ_ij > 0` and link-creation rates `ξ_ij > 0` of the links from community `j` to community `i`;
and awareness functions `f^br_ij` (link breaking) and `f^cr_ij` (link creation) of the triple
`(y_i, y_j, ȳ)` of two local prevalences and the mean prevalence, nonnegative on `[0, 1]³`, with
`ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0` for all `i, j`. Achterberg, Sensi and Sottile (2025,
Section 2) take the rates `δ_i`, `β_ij`, `ζ_ij`, `ξ_ij` nonnegative, `β` irreducible and the
awareness functions nonnegative on `[0, 1]³`, and from then on `f^br_ij` non-decreasing and
`f^cr_ij` non-increasing, which this formalization assumes only in item 5 of
`reproductionNumber_and_equilibria`; the positivity of `δ_i`, `ζ_ij` and `ξ_ij` and the condition
`ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0` are assumptions of this formalization. -/
structure Params (ι : Type*) where
  /-- The curing rate `δ_i` of community `i`. -/
  δ : ι → ℝ
  /-- The infection rate `β_ij` from community `j` to community `i`. -/
  β : Matrix ι ι ℝ
  /-- The link-breaking rate `ζ_ij` of the links from community `j` to community `i`. -/
  ζ : ι → ι → ℝ
  /-- The link-creation rate `ξ_ij` of the links from community `j` to community `i`. -/
  ξ : ι → ι → ℝ
  /-- The link-breaking awareness function `f^br_ij` of `(y_i, y_j, ȳ)`. -/
  fbr : ι → ι → ℝ × ℝ × ℝ → ℝ
  /-- The link-creation awareness function `f^cr_ij` of `(y_i, y_j, ȳ)`. -/
  fcr : ι → ι → ℝ × ℝ × ℝ → ℝ
  /-- Every curing rate is positive. -/
  δ_pos : ∀ i, 0 < δ i
  /-- The infection rates form an irreducible nonnegative matrix. -/
  β_irreducible : β.IsIrreducible
  /-- Every link-breaking rate is positive. -/
  ζ_pos : ∀ i j, 0 < ζ i j
  /-- Every link-creation rate is positive. -/
  ξ_pos : ∀ i j, 0 < ξ i j
  /-- The link-breaking awareness functions are nonnegative on `[0, 1]³`. -/
  fbr_nonneg : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 ≤ fbr i j x
  /-- The link-creation awareness functions are nonnegative on `[0, 1]³`. -/
  fcr_nonneg : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 ≤ fcr i j x
  /-- At zero prevalence, links are broken or created: `ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0`. -/
  rate_pos : ∀ i j, 0 < ζ i j * fbr i j 0 + ξ i j * fcr i j 0

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem zero_mem_cube : (0 : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  ⟨le_rfl, zero_le_one⟩

/-- **Awareness argument of the multigroup adaptive NIMFA model.** The argument `(y_i, y_j, ȳ)`
of the awareness functions `f^br_ij` and `f^cr_ij` at prevalences `y`, where `ȳ = (1/n) ∑_k y_k` is
the mean prevalence of the `n` communities. -/
noncomputable def awareness (y : ι → ℝ) (i j : ι) : ℝ × ℝ × ℝ :=
  (y i, y j, (∑ k, y k) / Fintype.card ι)

/-- **Feasible state of the multigroup adaptive NIMFA model.** A state `(y, z)` of prevalences
`y_i` and link densities `z_ij` is feasible when every `y_i` and every `z_ij` lies in `[0, 1]`. -/
def IsFeasible (y : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ ∀ i j, z i j ∈ Icc (0 : ℝ) 1

namespace Params

variable (p : Params ι)

/-- **Prevalence rate of the multigroup adaptive NIMFA model.** The right-hand side
`-δ_i y_i + (1 - y_i) ∑_j β_ij y_j z_ij` of the prevalence equation of community `i` (Achterberg,
Sensi and Sottile 2025, Eq. (2)), at prevalences `y` and link densities `z`. -/
def prevalenceRate (y : ι → ℝ) (z : ι → ι → ℝ) (i : ι) : ℝ :=
  -(p.δ i * y i) + (1 - y i) * ∑ j, p.β i j * y j * z i j

/-- **Link-density rate of the multigroup adaptive NIMFA model.** The right-hand side
`-ζ_ij z_ij f^br_ij(y_i, y_j, ȳ) + ξ_ij (1 - z_ij) f^cr_ij(y_i, y_j, ȳ)` of the equation of the
link density `z_ij` (Achterberg, Sensi and Sottile 2025, Eq. (2)), at prevalences `y` and link
densities `z`, with `ȳ = (1/n) ∑_k y_k`. -/
noncomputable def linkRate (y : ι → ℝ) (z : ι → ι → ℝ) (i j : ι) : ℝ :=
  -(p.ζ i j * z i j * p.fbr i j (awareness y i j)) +
    p.ξ i j * (1 - z i j) * p.fcr i j (awareness y i j)

/-- **Disease-free link densities of the multigroup adaptive NIMFA model.**
`z^DFE_ij = ξ_ij f^cr_ij(0) / (ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0))` (Achterberg, Sensi and Sottile
2025, Section 3.2). -/
noncomputable def zDFE (i j : ι) : ℝ :=
  p.ξ i j * p.fcr i j 0 / (p.ζ i j * p.fbr i j 0 + p.ξ i j * p.fcr i j 0)

/-- **Infection matrix of the multigroup adaptive NIMFA model.** The matrix `M_ij = β_ij z^DFE_ij`
of new infections at the disease-free equilibrium (Achterberg, Sensi and Sottile 2025,
Section 3.3). -/
noncomputable def infectionMatrix : Matrix ι ι ℝ :=
  of fun i j => p.β i j * p.zDFE i j

/-- **Next-generation matrix of the multigroup adaptive NIMFA model.**
`F = (β_ij z^DFE_ij / δ_i)_{i,j}` (Achterberg, Sensi and Sottile 2025, Eq. (4)). -/
noncomputable def nextGenMatrix : Matrix ι ι ℝ :=
  of fun i j => p.β i j / p.δ i * p.zDFE i j

/-- **Solution of the multigroup adaptive NIMFA model.** `(y, z)` is a solution on `[0, ∞)`: the
state `(y(t), z(t))` is feasible for every `t ≥ 0`, and each prevalence `y_i` and each link density
`z_ij` is differentiable at every `t > 0` and right-differentiable at `0` (derivative within
`[0, ∞)` at every `t ≥ 0`), with derivative given by `prevalenceRate` and `linkRate` at
`(y(t), z(t))`. -/
structure IsSolution (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ) : Prop where
  /-- The state stays feasible. -/
  feasible : ∀ t, 0 ≤ t → IsFeasible (y t) (z t)
  /-- The prevalence equations. -/
  hasDerivWithinAt_y : ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => y s i) (p.prevalenceRate (y t) (z t) i) (Ici 0) t
  /-- The link-density equations. -/
  hasDerivWithinAt_z : ∀ t, 0 ≤ t → ∀ i j,
    HasDerivWithinAt (fun s => z s i j) (p.linkRate (y t) (z t) i j) (Ici 0) t

/-- **Equilibrium of the multigroup adaptive NIMFA model.** `(y, z)` is an equilibrium: a feasible
state at which every `prevalenceRate` and every `linkRate` vanishes. -/
def IsEquilibrium (y : ι → ℝ) (z : ι → ι → ℝ) : Prop :=
  IsFeasible y z ∧ (∀ i, p.prevalenceRate y z i = 0) ∧ ∀ i j, p.linkRate y z i j = 0

/-! ### The disease-free equilibrium -/

theorem awareness_zero (i j : ι) : awareness (0 : ι → ℝ) i j = 0 := by
  simp [awareness, Prod.mk_zero_zero]

omit [Fintype ι] in
theorem zDFE_nonneg (i j : ι) : 0 ≤ p.zDFE i j :=
  div_nonneg (mul_nonneg (p.ξ_pos i j).le (p.fcr_nonneg i j 0 zero_mem_cube))
    (p.rate_pos i j).le

omit [Fintype ι] in
theorem zDFE_le_one (i j : ι) : p.zDFE i j ≤ 1 := by
  rw [zDFE, div_le_one (p.rate_pos i j)]
  have := mul_nonneg (p.ζ_pos i j).le (p.fbr_nonneg i j 0 zero_mem_cube)
  linarith

omit [Fintype ι] in
-- `z^DFE_ij` solves the link-density equation at zero prevalence.
theorem zDFE_mul (i j : ι) :
    p.zDFE i j * (p.ζ i j * p.fbr i j 0 + p.ξ i j * p.fcr i j 0) = p.ξ i j * p.fcr i j 0 := by
  rw [zDFE, div_mul_cancel₀ _ (p.rate_pos i j).ne']

theorem linkRate_zero (z : ι → ι → ℝ) (i j : ι) :
    p.linkRate 0 z i j =
      -((p.ζ i j * p.fbr i j 0 + p.ξ i j * p.fcr i j 0) * (z i j - p.zDFE i j)) := by
  simp only [linkRate, awareness_zero]
  have := p.zDFE_mul i j
  linear_combination -this

theorem isEquilibrium_zero_iff (z : ι → ι → ℝ) : p.IsEquilibrium 0 z ↔ z = p.zDFE := by
  constructor
  · rintro ⟨-, -, hz⟩
    funext i j
    have h := hz i j
    rw [linkRate_zero, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (p.rate_pos i j).ne'
    · linarith
  · rintro rfl
    refine ⟨⟨fun i => by simp, fun i j => ⟨p.zDFE_nonneg i j, p.zDFE_le_one i j⟩⟩,
      fun i => by simp [prevalenceRate], fun i j => by simp [linkRate_zero]⟩

/-! ### The next-generation matrix -/

variable [DecidableEq ι]

/-- **Basic reproduction number of the multigroup adaptive NIMFA model.** `R₀ = ρ(M V⁻¹)`
(`NextGenerationMatrix.R0`): the spectral radius of the next-generation matrix of van den Driessche
and Watmough with new infections `M_ij = β_ij z^DFE_ij` (`infectionMatrix`) and recoveries
`V = diag(δ_i)` (Achterberg, Sensi and Sottile 2025, Section 3.3). -/
noncomputable def R0 : ℝ :=
  NextGenerationMatrix.R0 p.infectionMatrix (diagonal p.δ)


/-- The inverse of a positive diagonal matrix. -/
private theorem inv_diagonal_of_pos {e : ι → ℝ} (he : ∀ i, 0 < e i) :
    (diagonal e)⁻¹ = diagonal fun i => (e i)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (he i).ne'

theorem nextGenMatrix_eq : p.nextGenMatrix = (diagonal p.δ)⁻¹ * p.infectionMatrix := by
  rw [inv_diagonal_of_pos p.δ_pos]
  ext i j
  simp [nextGenMatrix, infectionMatrix, diagonal_mul, div_eq_inv_mul, mul_assoc]

theorem R0_eq_spectralRadius :
    p.R0 = (spectralRadius ℂ (p.nextGenMatrix.map (algebraMap ℝ ℂ))).toReal := by
  rw [R0, NextGenerationMatrix.R0, nextGenMatrix_eq, Matrix.map_mul, Matrix.map_mul,
    Matrix.spectralRadius_mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem infectionMatrix_nonneg (i j : ι) : 0 ≤ p.infectionMatrix i j :=
  mul_nonneg (p.β_irreducible.nonneg i j) (p.zDFE_nonneg i j)

omit [Fintype ι] [DecidableEq ι] in
theorem nextGenMatrix_nonneg (i j : ι) : 0 ≤ p.nextGenMatrix i j :=
  mul_nonneg (div_nonneg (p.β_irreducible.nonneg i j) (p.δ_pos i).le) (p.zDFE_nonneg i j)

-- Fully homogeneous parameters: `R₀ = n (β / δ) ξ f^cr(0) / (ζ f^br(0) + ξ f^cr(0))`.
theorem R0_homogeneous [Nonempty ι] {δ₀ β₀ ζ₀ ξ₀ : ℝ} {f g : ℝ × ℝ × ℝ → ℝ}
    (hδ : ∀ i, p.δ i = δ₀) (hβ : ∀ i j, p.β i j = β₀) (hζ : ∀ i j, p.ζ i j = ζ₀)
    (hξ : ∀ i j, p.ξ i j = ξ₀) (hf : ∀ i j, p.fbr i j = f) (hg : ∀ i j, p.fcr i j = g) :
    p.R0 = Fintype.card ι * (β₀ / δ₀) * (ξ₀ * g 0 / (ζ₀ * f 0 + ξ₀ * g 0)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set c₀ := ξ₀ * g 0 / (ζ₀ * f 0 + ξ₀ * g 0) with hc₀
  have hz : ∀ i j, p.zDFE i j = c₀ := fun i j => by
    simp only [zDFE, hζ, hξ, hf, hg, hc₀]
  have hδ₀ : 0 < δ₀ := hδ i₀ ▸ p.δ_pos i₀
  have hM0 : ∀ i j, 0 ≤ p.infectionMatrix i j := p.infectionMatrix_nonneg
  have hrow : ∀ i, ∑ j, p.infectionMatrix i j = Fintype.card ι * (β₀ * c₀) := fun i => by
    simp [infectionMatrix, hβ, hz, Finset.sum_const, Finset.card_univ]
  have hdiag : diagonal p.δ = diagonal fun _ => δ₀ := by
    congr 1
    funext i
    exact hδ i
  have h := LevinsNetwork.persistenceNumber_of_rowSum hM0 hrow hδ₀
  unfold LevinsNetwork.persistenceNumber at h
  rw [R0, hdiag, h]
  ring

omit [Fintype ι] [DecidableEq ι] in
-- No link breaking at zero prevalence: every `z^DFE_ij = 1`.
theorem zDFE_eq_one_of_fbr_zero (h0 : ∀ i j, p.fbr i j 0 = 0) (i j : ι) : p.zDFE i j = 1 := by
  have hpos := p.rate_pos i j
  rw [h0, mul_zero, zero_add] at hpos
  rw [zDFE, h0, mul_zero, zero_add, div_self hpos.ne']

omit [Fintype ι] [DecidableEq ι] in
/-- **Without link breaking at zero prevalence, the next-generation matrix of the multigroup
adaptive NIMFA model is `(β_ij / δ_i)`.** Let `p` be parameters of the model (`Params`). If
`f^br_ij(0) = 0` for all `i, j`, then the next-generation matrix
`F = (β_ij z^DFE_ij / δ_i)_{i,j}` (`Params.nextGenMatrix`) equals `(β_ij / δ_i)_{i,j}`, since every
`z^DFE_ij = 1`.

Source: M. A. Achterberg, M. Sensi and S. Sottile, "A minimal model for multigroup adaptive SIS
epidemics", Chaos 35 (2025) 033127, Section 3.3 (numbering of arXiv:2407.17639v3). -/
theorem nextGenMatrix_of_fbr_zero (h0 : ∀ i j, p.fbr i j 0 = 0) :
    p.nextGenMatrix = of fun i j => p.β i j / p.δ i := by
  ext i j
  simp [nextGenMatrix, p.zDFE_eq_one_of_fbr_zero h0]

omit [DecidableEq ι] in
/-- **With every link density `1`, the multigroup adaptive NIMFA prevalence equations are the
static NIMFA system.** Let `p` be parameters of the model (`Params`). For all prevalences `y` and
every community `i`, the prevalence right-hand side at link densities `z_ij = 1`,
`-δ_i y_i + (1 - y_i) ∑_j β_ij y_j`, is the right-hand side `LevinsNetwork.field β δ y i` of the
static NIMFA (Lajmanovich–Yorke) system.

This is our derivation, not a statement of the source. M. A. Achterberg, M. Sensi and S. Sottile,
Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), remark that the standard NIMFA model
with link weights `z_ij(0)` is recovered when every `ζ_ij = ξ_ij = 0` (Section 2). -/
theorem prevalenceRate_one (y : ι → ℝ) (i : ι) :
    p.prevalenceRate y (fun _ _ => 1) i = LevinsNetwork.field p.β p.δ y i := by
  simp only [prevalenceRate, LevinsNetwork.field, mulVec, dotProduct, mul_one]
  ring

/-! ### Stability notions for the disease-free equilibrium -/

/-- **Lyapunov stability of the disease-free equilibrium of the multigroup adaptive NIMFA
model.** For every `ε > 0` there is `η > 0` such that every solution with `‖y(0)‖ < η` and
`‖z(0) - z^DFE‖ < η` satisfies `‖y(t)‖ < ε` and `‖z(t) - z^DFE‖ < ε` for all `t ≥ 0` (sup
norms). -/
def IsStableDFE : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z →
    ‖y 0‖ < η → ‖z 0 - p.zDFE‖ < η → ∀ t, 0 ≤ t → ‖y t‖ < ε ∧ ‖z t - p.zDFE‖ < ε

/-- **Global attraction to the disease-free equilibrium of the multigroup adaptive NIMFA
model.** Every solution has `y(t) → 0` and `z(t) → z^DFE` as `t → ∞`. -/
def IsGloballyAttractingDFE : Prop :=
  ∀ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z →
    Tendsto y atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 p.zDFE)

end Params

/-! ### Comparison lemmas -/

omit [Fintype ι] in
/-- Grönwall from a time `T ≥ 0`: `u' ≤ -a u` on `[T, ∞)` gives `u t ≤ e^{-a (t - T)} u T`. -/
private theorem le_exp_mul_sub {u u' : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (h : ∀ t, T ≤ t → u' t ≤ -a * u t) {t : ℝ} (ht : T ≤ t) :
    u t ≤ exp (-a * (t - T)) * u T := by
  have hsub : ∀ x, T ≤ x → Ici x ⊆ Ici (0 : ℝ) := fun x hx => Ici_subset_Ici.2 (hT.trans hx)
  have H := le_gronwallBound_of_liminf_deriv_right_le (f := u) (f' := u') (δ := u T) (K := -a)
    (ε := 0) (a := T) (b := t)
    (fun x hx => (hu x hx.1).continuousWithinAt.mono (Icc_subset_Ici_self.trans (hsub T le_rfl)))
    (fun x hx _r hr => ((hu x hx.1).mono (hsub x hx.1)).liminf_right_slope_le hr)
    le_rfl (fun x hx => by simpa using h x hx.1) t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, mul_comm] at H

omit [Fintype ι] in
/-- Grönwall from a time `T ≥ 0`, lower form: `u' ≥ -a u` on `[T, ∞)` gives
`e^{-a (t - T)} u T ≤ u t`. -/
private theorem exp_mul_sub_le {u u' : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (h : ∀ t, T ≤ t → -a * u t ≤ u' t) {t : ℝ} (ht : T ≤ t) :
    exp (-a * (t - T)) * u T ≤ u t := by
  have H := le_exp_mul_sub (u := fun s => -u s) (u' := fun s => -u' s) (a := a) hT
    (fun s hs => (hu s hs).neg) (fun s hs => by have := h s hs; linarith) ht
  have e : exp (-a * (t - T)) * -u T = -(exp (-a * (t - T)) * u T) := mul_neg _ _
  linarith

omit [Fintype ι] in
private theorem tendsto_exp_neg_mul_sub {a T : ℝ} (ha : 0 < a) :
    Tendsto (fun t => exp (-a * (t - T))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t - T) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr fun t => by
      simp [sub_eq_add_neg]
  have h2 : Tendsto (fun t : ℝ => -a * (t - T)) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
    exact this.congr fun t => by simp [neg_mul]
  exact Real.tendsto_exp_atBot.comp h2

omit [Fintype ι] in
theorem mem_cube_iff {x : ℝ × ℝ × ℝ} :
    x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔
      x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.2 ∈ Icc (0 : ℝ) 1 := by
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  tauto

theorem mean_le {y : ι → ℝ} {η : ℝ} (hη : 0 ≤ η) (hy : ∀ k, y k ≤ η) :
    (∑ k, y k) / Fintype.card ι ≤ η := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hη ?_
  calc ∑ k, y k ≤ ∑ _k : ι, η := Finset.sum_le_sum fun k _ => hy k
    _ = η * Fintype.card ι := by simp [mul_comm]

theorem mean_nonneg {y : ι → ℝ} (hy : ∀ k, 0 ≤ y k) : 0 ≤ (∑ k, y k) / Fintype.card ι :=
  div_nonneg (Finset.sum_nonneg fun k _ => hy k) (Nat.cast_nonneg _)

theorem awareness_mem_cube {y : ι → ℝ} (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (i j : ι) :
    awareness y i j ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  mem_cube_iff.2 ⟨hy i, hy j, mean_nonneg fun k => (hy k).1, mean_le zero_le_one fun k => (hy k).2⟩

theorem zero_le_awareness {y : ι → ℝ} (hy : ∀ k, 0 ≤ y k) (i j : ι) :
    (0 : ℝ × ℝ × ℝ) ≤ awareness y i j := by
  simp only [awareness, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hy i, hy j, mean_nonneg hy⟩

theorem awareness_le {y : ι → ℝ} {η : ℝ} (hη : 0 ≤ η) (hy : ∀ k, y k ≤ η) (i j : ι) :
    awareness y i j ≤ (η, η, η) := by
  simp only [awareness, Prod.le_def]
  exact ⟨hy i, hy j, mean_le hη hy⟩

namespace Params

variable (p : Params ι) [DecidableEq ι]

/-- The relaxation rate `ζ_ij f^br_ij(c) + ξ_ij f^cr_ij(c)` at an awareness level `c`. -/
private noncomputable def relaxRate (c : ℝ × ℝ × ℝ) (i j : ι) : ℝ :=
  p.ζ i j * p.fbr i j c + p.ξ i j * p.fcr i j c

/-- The relaxation target `ξ_ij f^cr_ij(c) / (ζ_ij f^br_ij(c) + ξ_ij f^cr_ij(c))`. -/
private noncomputable def relaxTarget (c : ℝ × ℝ × ℝ) (i j : ι) : ℝ :=
  p.ξ i j * p.fcr i j c / p.relaxRate c i j

omit [Fintype ι] [DecidableEq ι] in
private theorem relaxRate_nonneg {c : ℝ × ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (i j : ι) :
    0 ≤ p.relaxRate c i j :=
  add_nonneg (mul_nonneg (p.ζ_pos i j).le (p.fbr_nonneg i j c hc))
    (mul_nonneg (p.ξ_pos i j).le (p.fcr_nonneg i j c hc))

omit [Fintype ι] [DecidableEq ι] in
private theorem relaxRate_mul_relaxTarget {c : ℝ × ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (i j : ι) : p.relaxRate c i j * p.relaxTarget c i j = p.ξ i j * p.fcr i j c := by
  have h1 := mul_nonneg (p.ζ_pos i j).le (p.fbr_nonneg i j c hc)
  have h2 := mul_nonneg (p.ξ_pos i j).le (p.fcr_nonneg i j c hc)
  unfold relaxTarget
  rcases (p.relaxRate_nonneg hc i j).eq_or_lt with h | h
  · have : p.ξ i j * p.fcr i j c = 0 := by unfold relaxRate at h; linarith
    rw [← h, this, zero_mul]
  · field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem relaxTarget_mem {c : ℝ × ℝ × ℝ} (hc : c ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (i j : ι) :
    p.relaxTarget c i j ∈ Icc (0 : ℝ) 1 := by
  have h1 := mul_nonneg (p.ζ_pos i j).le (p.fbr_nonneg i j c hc)
  have h2 := mul_nonneg (p.ξ_pos i j).le (p.fcr_nonneg i j c hc)
  refine ⟨div_nonneg h2 (p.relaxRate_nonneg hc i j),
    div_le_one_of_le₀ ?_ (p.relaxRate_nonneg hc i j)⟩
  unfold relaxRate
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem relaxTarget_zero (i j : ι) : p.relaxTarget 0 i j = p.zDFE i j := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem relaxRate_zero_pos (i j : ι) : 0 < p.relaxRate 0 i j := p.rate_pos i j

omit [DecidableEq ι] in
/-- Under monotone awareness, at a feasible state the link rate is at most the relaxation toward
`z^DFE`: `ż_ij ≤ -(ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0)) (z_ij - z^DFE_ij)`. -/
private theorem linkRate_le_of_mono
    (hmono : ∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1))
    {y : ι → ℝ} {z : ι → ι → ℝ} (hyz : IsFeasible y z) (i j : ι) :
    p.linkRate y z i j ≤ -(p.relaxRate 0 i j * (z i j - p.zDFE i j)) := by
  have hc := awareness_mem_cube hyz.1 i j
  have h0 := zero_le_awareness (fun k => (hyz.1 k).1) i j
  have hf : p.fbr i j 0 ≤ p.fbr i j (awareness y i j) := (hmono i j).1 zero_mem_cube hc h0
  have hg : p.fcr i j (awareness y i j) ≤ p.fcr i j 0 := (hmono i j).2 zero_mem_cube hc h0
  have hz := hyz.2 i j
  have key := p.zDFE_mul i j
  have e1 : p.ζ i j * z i j * p.fbr i j 0 ≤ p.ζ i j * z i j * p.fbr i j (awareness y i j) :=
    mul_le_mul_of_nonneg_left hf (mul_nonneg (p.ζ_pos i j).le hz.1)
  have e2 : p.ξ i j * (1 - z i j) * p.fcr i j (awareness y i j) ≤
      p.ξ i j * (1 - z i j) * p.fcr i j 0 :=
    mul_le_mul_of_nonneg_left hg (mul_nonneg (p.ξ_pos i j).le (sub_nonneg.2 hz.2))
  unfold linkRate relaxRate
  linear_combination e1 + e2 - key

omit [DecidableEq ι] in
/-- Under monotone awareness, at a feasible state with every prevalence at most `η ∈ [0, 1]`,
the link rate is at least the relaxation toward the target at awareness level `(η, η, η)`. -/
private theorem le_linkRate_of_mono
    (hmono : ∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1))
    {y : ι → ℝ} {z : ι → ι → ℝ} (hyz : IsFeasible y z) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (hy : ∀ k, y k ≤ η) (i j : ι) :
    -(p.relaxRate (η, η, η) i j * (z i j - p.relaxTarget (η, η, η) i j)) ≤
      p.linkRate y z i j := by
  have hc := awareness_mem_cube hyz.1 i j
  have hcη : ((η, η, η) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := mem_cube_iff.2 ⟨hη, hη, hη⟩
  have hle := awareness_le hη.1 hy i j
  have hf : p.fbr i j (awareness y i j) ≤ p.fbr i j (η, η, η) := (hmono i j).1 hc hcη hle
  have hg : p.fcr i j (η, η, η) ≤ p.fcr i j (awareness y i j) := (hmono i j).2 hc hcη hle
  have hz := hyz.2 i j
  have key := p.relaxRate_mul_relaxTarget hcη i j
  have e1 : p.ζ i j * z i j * p.fbr i j (awareness y i j) ≤
      p.ζ i j * z i j * p.fbr i j (η, η, η) :=
    mul_le_mul_of_nonneg_left hf (mul_nonneg (p.ζ_pos i j).le hz.1)
  have e2 : p.ξ i j * (1 - z i j) * p.fcr i j (η, η, η) ≤
      p.ξ i j * (1 - z i j) * p.fcr i j (awareness y i j) :=
    mul_le_mul_of_nonneg_left hg (mul_nonneg (p.ξ_pos i j).le (sub_nonneg.2 hz.2))
  unfold linkRate
  unfold relaxRate at key ⊢
  linear_combination e1 + e2 + key

omit [DecidableEq ι] in
variable {p} in
/-- A weighted total prevalence `∑_i w_i y_i` of a solution has derivative `∑_i w_i ẏ_i` within
`[0, ∞)` at every `t ≥ 0`. -/
private theorem IsSolution.hasDerivWithinAt_sum {y : ℝ → ι → ℝ} {z : ℝ → ι → ι → ℝ}
    (hs : p.IsSolution y z) (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∑ i, w i * y s i)
      (∑ i, w i * p.prevalenceRate (y t) (z t) i) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun i _ => (hs.hasDerivWithinAt_y t ht i).const_mul (w i)

omit [DecidableEq ι] in
private theorem sum_mul_sum_swap (u y : ι → ℝ) (c : ι → ι → ℝ) :
    ∑ i, u i * ∑ j, c i j * y j = ∑ k, y k * ∑ j, u j * c j k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Below the threshold there is `u > 0` with `uᵀ (M - diag δ) = -𝟙ᵀ`. -/
private theorem exists_lyapunov_vector (hR : p.R0 < 1) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ k, ∑ j, u j * p.infectionMatrix j k = p.δ k * u k - 1 := by
  have hM := p.infectionMatrix_nonneg
  have hH : (p.infectionMatrix - diagonal p.δ).IsHurwitz :=
    (NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hM
      (isNonsingularMMatrix_diagonal p.δ_pos)).2 hR
  set B : Matrix ι ι ℝ := diagonal p.δ - p.infectionMatrixᵀ with hB_def
  have hB : B.IsNonsingularMMatrix := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp [B, diagonal_apply_ne _ hij, hM j i]
    · have hneg : -B = (p.infectionMatrix - diagonal p.δ)ᵀ := by
        simp [B, transpose_sub, diagonal_transpose]
      rw [hneg]
      exact isHurwitz_transpose_iff.2 hH
  set u : ι → ℝ := B⁻¹ *ᵥ fun _ => 1 with hu_def
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    simp only [hu_def, mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hB.inv_nonneg i j) zero_le_one
  have hBu : B *ᵥ u = fun _ => 1 := by
    rw [hu_def, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit),
      one_mulVec]
  have hcol : ∀ k, ∑ j, u j * p.infectionMatrix j k = p.δ k * u k - 1 := by
    intro k
    have h1 : (B *ᵥ u) k = 1 := by rw [hBu]
    have h2 : (p.infectionMatrixᵀ *ᵥ u) k = ∑ j, u j * p.infectionMatrix j k := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hB_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal, h2] at h1
    linarith
  refine ⟨u, fun k => ?_, hcol⟩
  have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hu0 j) (hM j k)
  have h := hcol k
  exact pos_of_mul_pos_right (by linarith : 0 < p.δ k * u k) (p.δ_pos k).le

omit [DecidableEq ι] in
/-- With `u > 0`, `uᵀ (M - diag δ) = -𝟙ᵀ`, and `η` with `η ∑_j u_j β_jk ≤ 1/2` for every `k`: at
a feasible state with link densities at most `z^DFE + η`, the weighted prevalence rate
`∑_i u_i ẏ_i` is at most `-(1/2) ∑_k y_k`. -/
private theorem weighted_rate_le {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hcol : ∀ k, ∑ j, u j * p.infectionMatrix j k = p.δ k * u k - 1)
    {η : ℝ} (hη : ∀ k, η * ∑ j, u j * p.β j k ≤ 1 / 2)
    {y : ι → ℝ} {z : ι → ι → ℝ} (hyz : IsFeasible y z) (hz : ∀ i j, z i j ≤ p.zDFE i j + η) :
    ∑ i, u i * p.prevalenceRate y z i ≤ -(1 / 2) * ∑ k, y k := by
  have hy0 : ∀ k, 0 ≤ y k := fun k => (hyz.1 k).1
  have hβ := p.β_irreducible.nonneg
  have step : ∀ i, p.prevalenceRate y z i ≤
      -(p.δ i * y i) + ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j := by
    intro i
    have hS : 0 ≤ ∑ j, p.β i j * y j * z i j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hβ i j) (hy0 j)) (hyz.2 i j).1
    have hS' : ∑ j, p.β i j * y j * z i j ≤ ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j :=
      Finset.sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left (hz i j) (mul_nonneg (hβ i j) (hy0 j))
        simp only [infectionMatrix, of_apply]
        linarith
    simp only [prevalenceRate]
    nlinarith [mul_nonneg (hy0 i) hS]
  have hsum : ∑ i, u i * (-(p.δ i * y i) + ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j) =
      ∑ k, y k * (-(p.δ k * u k) + ∑ j, u j * (p.infectionMatrix j k + η * p.β j k)) := by
    have h1 : ∑ i, u i * (-(p.δ i * y i) + ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j) =
        ∑ i, -(p.δ i * u i * y i) +
          ∑ i, u i * ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, sum_mul_sum_swap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k, -(p.δ k * u k) + ∑ j, u j * (p.infectionMatrix j k + η * p.β j k) ≤
      -(1 / 2) := by
    intro k
    have h2 : ∑ j, u j * (p.infectionMatrix j k + η * p.β j k) =
        ∑ j, u j * p.infectionMatrix j k + η * ∑ j, u j * p.β j k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, hcol k]
    linarith [hη k]
  calc ∑ i, u i * p.prevalenceRate y z i
      ≤ ∑ i, u i * (-(p.δ i * y i) + ∑ j, (p.infectionMatrix i j + η * p.β i j) * y j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hu i).le
    _ = ∑ k, y k * (-(p.δ k * u k) + ∑ j, u j * (p.infectionMatrix j k + η * p.β j k)) := hsum
    _ ≤ ∑ k, y k * (-(1 / 2)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (hy0 k)
    _ = -(1 / 2) * ∑ k, y k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- If the awareness functions are continuous at `0` within `[0, 1]³`, then for every `θ > 0`
there is `η ∈ (0, 1]` such that every relaxation target at the awareness level `(η, η, η)` lies
within `θ` of `z^DFE` and every relaxation rate at that level is positive. -/
private theorem exists_level_near_zero [Finite ι]
    (hcont : ∀ i j, ContinuousWithinAt (p.fbr i j) (Icc 0 1) 0 ∧
      ContinuousWithinAt (p.fcr i j) (Icc 0 1) 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ i j,
      |p.relaxTarget (η, η, η) i j - p.zDFE i j| < θ ∧ 0 < p.relaxRate (η, η, η) i j := by
  set g : ℝ → ℝ × ℝ × ℝ := fun η => (η, η, η) with hg
  have hgc : Continuous g := by fun_prop
  have hmaps : MapsTo g (Icc 0 1) (Icc (0 : ℝ × ℝ × ℝ) 1) := fun η hη => mem_cube_iff.2 ⟨hη, hη, hη⟩
  have hev : ∀ i j, ∀ᶠ η in 𝓝[Icc 0 1] (0 : ℝ),
      |p.relaxTarget (g η) i j - p.zDFE i j| < θ ∧ 0 < p.relaxRate (g η) i j := by
    intro i j
    have hf : ContinuousWithinAt (fun η => p.fbr i j (g η)) (Icc 0 1) 0 :=
      (hcont i j).1.comp_of_eq hgc.continuousWithinAt hmaps rfl
    have hc : ContinuousWithinAt (fun η => p.fcr i j (g η)) (Icc 0 1) 0 :=
      (hcont i j).2.comp_of_eq hgc.continuousWithinAt hmaps rfl
    have hr : ContinuousWithinAt (fun η => p.relaxRate (g η) i j) (Icc 0 1) 0 :=
      (hf.const_mul (p.ζ i j)).add (hc.const_mul (p.ξ i j))
    have hr0 : p.relaxRate (g 0) i j ≠ 0 := (p.relaxRate_zero_pos i j).ne'
    have ht : ContinuousWithinAt (fun η => p.relaxTarget (g η) i j) (Icc 0 1) 0 :=
      (hc.const_mul (p.ξ i j)).div hr hr0
    have h1 : ∀ᶠ η in 𝓝[Icc 0 1] (0 : ℝ), |p.relaxTarget (g η) i j - p.zDFE i j| < θ := by
      have := ht.tendsto
      rw [show p.relaxTarget (g 0) i j = p.zDFE i j from rfl] at this
      exact (Metric.tendsto_nhds.1 this θ hθ).mono fun η h => by rwa [Real.dist_eq] at h
    have h2 : ∀ᶠ η in 𝓝[Icc 0 1] (0 : ℝ), 0 < p.relaxRate (g η) i j :=
      hr.tendsto.eventually (lt_mem_nhds (p.relaxRate_zero_pos i j))
    exact h1.and h2
  have hall := Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hev i)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨ε, hε, hεP⟩ := hall
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, ?_⟩
  refine hεP ?_ ⟨by positivity, min_le_right _ _⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

omit [DecidableEq ι] in
variable {p} in
/-- Under monotone awareness every solution satisfies
`z_ij(t) - z^DFE_ij ≤ e^{-a_ij t} (z_ij(0) - z^DFE_ij)` for `t ≥ 0`, with
`a_ij = ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0)`. -/
private theorem IsSolution.sub_zDFE_le
    (hmono : ∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1))
    {y : ℝ → ι → ℝ} {z : ℝ → ι → ι → ℝ} (hs : p.IsSolution y z) {t : ℝ} (ht : 0 ≤ t)
    (i j : ι) :
    z t i j - p.zDFE i j ≤ exp (-p.relaxRate 0 i j * t) * (z 0 i j - p.zDFE i j) := by
  have := le_exp_mul_sub (u := fun s => z s i j - p.zDFE i j)
    (u' := fun s => p.linkRate (y s) (z s) i j) (a := p.relaxRate 0 i j) le_rfl
    (fun s hs' => (hs.hasDerivWithinAt_z s hs' i j).sub_const _)
    (fun s hs' => by
      have := p.linkRate_le_of_mono hmono (hs.feasible s hs') i j
      linarith) ht
  simpa using this

omit [DecidableEq ι] in
variable {p} in
/-- Under monotone awareness, while every prevalence stays at most `η ∈ [0, 1]` after time
`T ≥ 0`, the link densities stay above the relaxation toward the target at level `(η, η, η)`. -/
private theorem IsSolution.le_sub_relaxTarget
    (hmono : ∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1))
    {y : ℝ → ι → ℝ} {z : ℝ → ι → ι → ℝ} (hs : p.IsSolution y z) {η T : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) (hy : ∀ s, T ≤ s → ∀ k, y s k ≤ η) {t : ℝ}
    (ht : T ≤ t) (i j : ι) :
    exp (-p.relaxRate (η, η, η) i j * (t - T)) * (z T i j - p.relaxTarget (η, η, η) i j) ≤
      z t i j - p.relaxTarget (η, η, η) i j := by
  refine exp_mul_sub_le (u := fun s => z s i j - p.relaxTarget (η, η, η) i j)
    (u' := fun s => p.linkRate (y s) (z s) i j) (a := p.relaxRate (η, η, η) i j) hT
    (fun s hs' => (hs.hasDerivWithinAt_z s (hT.trans hs') i j).sub_const _)
    (fun s hs' => ?_) ht
  have := p.le_linkRate_of_mono hmono (hs.feasible s (hT.trans hs')) hη (hy s hs') i j
  linarith

omit [DecidableEq ι] in
variable {p} in
/-- With `u > 0`, `uᵀ (M - diag δ) = -𝟙ᵀ`, and `η` with `η ∑_j u_j β_jk ≤ 1/2` for every `k`:
while the link densities of a solution stay below `z^DFE + η` after time `T ≥ 0`, the weighted
prevalence `L = ∑ u_k y_k` satisfies `L(t) ≤ e^{-κ (t - T)} L(T)` for `t ≥ T`, with
`κ = 1 / (2 (1 + ∑_k u_k))`. -/
private theorem IsSolution.weighted_le {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hcol : ∀ k, ∑ j, u j * p.infectionMatrix j k = p.δ k * u k - 1)
    {η : ℝ} (hη : ∀ k, η * ∑ j, u j * p.β j k ≤ 1 / 2)
    {y : ℝ → ι → ℝ} {z : ℝ → ι → ι → ℝ} (hs : p.IsSolution y z) {T : ℝ} (hT : 0 ≤ T)
    (hz : ∀ s, T ≤ s → ∀ i j, z s i j ≤ p.zDFE i j + η) {t : ℝ} (ht : T ≤ t) :
    ∑ k, u k * y t k ≤ exp (-(1 / (2 * (1 + ∑ k, u k))) * (t - T)) * ∑ k, u k * y T k := by
  set S := ∑ k, u k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (hu k).le
  refine le_exp_mul_sub (u := fun s => ∑ k, u k * y s k)
    (u' := fun s => ∑ k, u k * p.prevalenceRate (y s) (z s) k) hT
    (fun s hs' => hs.hasDerivWithinAt_sum u (hT.trans hs')) (fun s hs' => ?_) ht
  have hfeas := hs.feasible s (hT.trans hs')
  have h1 := p.weighted_rate_le hu hcol hη hfeas (hz s hs')
  have hy0 : ∀ k, 0 ≤ y s k := fun k => (hfeas.1 k).1
  have h2 : ∑ k, u k * y s k ≤ (1 + S) * ∑ k, y s k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hy0 k)
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hu j).le) (Finset.mem_univ k)
    linarith
  have h3 : 1 / (2 * (1 + S)) * ∑ k, u k * y s k ≤ 1 / 2 * ∑ k, y s k := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

-- Item 6 of the main theorem: global stability below the threshold.
theorem isStableDFE_and_isGloballyAttractingDFE [Nonempty ι]
    (hmono : ∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1))
    (hcont : ∀ i j, ContinuousWithinAt (p.fbr i j) (Icc 0 1) 0 ∧
      ContinuousWithinAt (p.fcr i j) (Icc 0 1) 0)
    (hR : p.R0 < 1) : p.IsStableDFE ∧ p.IsGloballyAttractingDFE := by
  obtain ⟨u, hu, hcol⟩ := p.exists_lyapunov_vector hR
  set S := ∑ k, u k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (hu k).le
  set B := ∑ k, ∑ j, u j * p.β j k + 1 with hB
  have hβ := p.β_irreducible.nonneg
  have hBk : ∀ k, ∑ j, u j * p.β j k ≤ B := fun k => by
    have := Finset.single_le_sum (f := fun k => ∑ j, u j * p.β j k)
      (fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hu j).le (hβ j k)) (Finset.mem_univ k)
    linarith
  have hB0 : 0 < B := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (hu j).le (hβ j k)
    linarith
  set η₁ := 1 / (2 * B) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁k : ∀ k, η₁ * ∑ j, u j * p.β j k ≤ 1 / 2 := fun k => by
    rw [hη₁, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [hBk k]
  set κ := 1 / (2 * (1 + S)) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min u
  have humin : 0 < u k₀ := hu k₀
  have hL0 : ∀ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z → ∀ s, 0 ≤ s →
      0 ≤ ∑ k, u k * y s k := fun y z hs s hs' =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hu k).le ((hs.feasible s hs').1 k).1
  have hyL : ∀ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z → ∀ s, 0 ≤ s → ∀ k,
      u k * y s k ≤ ∑ k, u k * y s k := fun y z hs s hs' k =>
    Finset.single_le_sum (f := fun k => u k * y s k)
      (fun k _ => mul_nonneg (hu k).le ((hs.feasible s hs').1 k).1) (Finset.mem_univ k)
  constructor
  · -- Lyapunov stability
    intro ε hε
    obtain ⟨η₂, hη₂0, hη₂1, hη₂⟩ := p.exists_level_near_zero hcont (half_pos hε)
    set m := min ε η₂ with hm
    have hm0 : 0 < m := lt_min hε hη₂0
    set δ' := min (min η₁ (ε / 2)) (m * u k₀ / (S + 1)) with hδ'
    have hδ'0 : 0 < δ' := by positivity
    refine ⟨δ', hδ'0, fun y z hs hy0 hz0 t ht => ?_⟩
    have hy0' : ∀ k, y 0 k < δ' := fun k =>
      (le_abs_self _).trans_lt ((norm_le_pi_norm (y 0) k).trans_lt hy0)
    have hz0' : ∀ i j, |z 0 i j - p.zDFE i j| < δ' := fun i j =>
      (norm_le_pi_norm ((z 0 - p.zDFE) i) j).trans_lt
        ((norm_le_pi_norm (z 0 - p.zDFE) i).trans_lt hz0)
    -- the link densities stay below `z^DFE + δ'`
    have hzu : ∀ s, 0 ≤ s → ∀ i j, z s i j - p.zDFE i j < δ' := fun s hs' i j => by
      have h1 := hs.sub_zDFE_le hmono hs' i j
      have h2 : exp (-p.relaxRate 0 i j * s) * (z 0 i j - p.zDFE i j) ≤ |z 0 i j - p.zDFE i j| := by
        rcases le_or_gt 0 (z 0 i j - p.zDFE i j) with h | h
        · calc exp (-p.relaxRate 0 i j * s) * (z 0 i j - p.zDFE i j)
              ≤ 1 * (z 0 i j - p.zDFE i j) := by
                refine mul_le_mul_of_nonneg_right ?_ h
                exact exp_le_one_iff.2 (by nlinarith [p.relaxRate_zero_pos i j])
            _ ≤ |z 0 i j - p.zDFE i j| := by rw [one_mul]; exact le_abs_self _
        · exact (mul_neg_of_pos_of_neg (exp_pos _) h).le.trans (abs_nonneg _)
      linarith [hz0' i j]
    -- so the weighted prevalence decays from time 0
    have hLdec : ∀ s, 0 ≤ s → ∑ k, u k * y s k ≤ ∑ k, u k * y 0 k := fun s hs' => by
      have hδη : δ' ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hzη : ∀ r, 0 ≤ r → ∀ i j, z r i j ≤ p.zDFE i j + η₁ := fun r hr i j => by
        linarith [hzu r hr i j]
      have h1 := hs.weighted_le hu hcol hη₁k le_rfl hzη hs'
      have h2 : exp (-κ * (s - 0)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have h3 := hL0 y z hs 0 le_rfl
      calc ∑ k, u k * y s k ≤ exp (-κ * (s - 0)) * ∑ k, u k * y 0 k := h1
        _ ≤ 1 * ∑ k, u k * y 0 k := mul_le_mul_of_nonneg_right h2 h3
        _ = ∑ k, u k * y 0 k := one_mul _
    have hLinit : ∑ k, u k * y 0 k ≤ S * δ' := by
      rw [hS, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy0' k).le (hu k).le
    have hys : ∀ s, 0 ≤ s → ∀ k, y s k < m := fun s hs' k => by
      by_contra hcon
      push Not at hcon
      have h1 : u k₀ * m ≤ u k * y s k :=
        mul_le_mul (hk₀ k) hcon hm0.le (hu k).le
      have h2 : S * δ' ≤ S * (m * u k₀ / (S + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hS0
      have h3 : S * (m * u k₀ / (S + 1)) < u k₀ * m := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos humin hm0]
      linarith [hyL y z hs s hs' k, hLdec s hs']
    -- the link densities stay above the target at level `(η₂, η₂, η₂)`
    have hzl : ∀ i j, -(ε / 2) < z t i j - p.zDFE i j := fun i j => by
      have hη₂m : η₂ ∈ Icc (0 : ℝ) 1 := ⟨hη₂0.le, hη₂1⟩
      have h1 := hs.le_sub_relaxTarget hmono hη₂m le_rfl
        (fun s hs' k => (hys s hs' k).le.trans (min_le_right _ _)) ht i j
      have h2 := hη₂ i j
      rw [abs_lt] at h2
      rcases le_or_gt 0 (z 0 i j - p.relaxTarget (η₂, η₂, η₂) i j) with h | h
      · have := mul_nonneg (exp_pos (-p.relaxRate (η₂, η₂, η₂) i j * (t - 0))).le h
        linarith
      · have h3 : exp (-p.relaxRate (η₂, η₂, η₂) i j * (t - 0)) ≤ 1 :=
          exp_le_one_iff.2 (by nlinarith [h2.2, (hη₂ i j).2])
        have h4 : z 0 i j - p.relaxTarget (η₂, η₂, η₂) i j ≤
            exp (-p.relaxRate (η₂, η₂, η₂) i j * (t - 0)) *
              (z 0 i j - p.relaxTarget (η₂, η₂, η₂) i j) := by
          nlinarith [exp_pos (-p.relaxRate (η₂, η₂, η₂) i j * (t - 0))]
        have h5 := hz0' i j
        rw [abs_lt] at h5
        have h6 : δ' ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
    refine ⟨(pi_norm_lt_iff hε).2 fun k => ?_, (pi_norm_lt_iff hε).2 fun i => ?_⟩
    · rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [((hs.feasible t ht).1 k).1], (hys t ht k).trans_le (min_le_left _ _)⟩
    · refine (pi_norm_lt_iff hε).2 fun j => ?_
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      have h6 : δ' ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hzl i j], by linarith [hzu t ht i j]⟩
  · -- global attraction
    intro y z hs
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Finite.exists_min fun ij : ι × ι => p.relaxRate 0 ij.1 ij.2
    set amin := p.relaxRate 0 i₀ j₀ with hamin
    have hamin0 : 0 < amin := p.relaxRate_zero_pos i₀ j₀
    -- `z_ij(t) - z^DFE_ij ≤ e^{-amin t}`
    have hzup : ∀ t, 0 ≤ t → ∀ i j, z t i j - p.zDFE i j ≤ exp (-amin * t) := fun t ht i j => by
      have h1 := hs.sub_zDFE_le hmono ht i j
      have h2 : z 0 i j - p.zDFE i j ≤ 1 := by
        linarith [((hs.feasible 0 le_rfl).2 i j).2, p.zDFE_nonneg i j]
      have h3 : exp (-p.relaxRate 0 i j * t) ≤ exp (-amin * t) :=
        exp_le_exp.2 (by nlinarith [hij₀ (i, j)])
      calc z t i j - p.zDFE i j ≤ exp (-p.relaxRate 0 i j * t) * (z 0 i j - p.zDFE i j) := h1
        _ ≤ exp (-p.relaxRate 0 i j * t) * 1 :=
            mul_le_mul_of_nonneg_left h2 (exp_pos _).le
        _ ≤ exp (-amin * t) := by rw [mul_one]; exact h3
    have hexp : Tendsto (fun t => exp (-amin * t)) atTop (𝓝 0) :=
      (tendsto_exp_neg_mul_sub (T := 0) hamin0).congr fun t => by rw [sub_zero]
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hexp.eventually (gt_mem_nhds hη₁0)).and
      (eventually_ge_atTop 0))
    have hT₁0 : 0 ≤ T₁ := (hT₁ T₁ le_rfl).2
    have hzT : ∀ t, T₁ ≤ t → ∀ i j, z t i j ≤ p.zDFE i j + η₁ := fun t ht i j => by
      have h1 := hzup t (hT₁0.trans ht) i j
      have h2 : exp (-amin * t) ≤ exp (-amin * T₁) := exp_le_exp.2 (by nlinarith)
      linarith [(hT₁ T₁ le_rfl).1]
    have hLdec : ∀ t, T₁ ≤ t → ∑ k, u k * y t k ≤ exp (-κ * (t - T₁)) * ∑ k, u k * y T₁ k :=
      fun t ht => hs.weighted_le hu hcol hη₁k hT₁0 hzT ht
    have hexpκ : Tendsto (fun t => exp (-κ * (t - T₁)) * ∑ k, u k * y T₁ k) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_sub (T := T₁) hκ0).mul_const (∑ k, u k * y T₁ k)
    have hy : Tendsto y atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun k => ?_
      have hk : Tendsto (fun t => (exp (-κ * (t - T₁)) * ∑ k, u k * y T₁ k) / u k) atTop
          (𝓝 0) := by simpa using hexpκ.div_const (u k)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact ((hs.feasible t ht).1 k).1
      · filter_upwards [eventually_ge_atTop T₁] with t ht
        rw [le_div_iff₀ (hu k), mul_comm]
        exact (hyL y z hs t (hT₁0.trans ht) k).trans (hLdec t ht)
    refine ⟨hy, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
    rw [tendsto_order]
    constructor
    · intro a' ha'
      obtain ⟨η, hη0, hη1, hη⟩ := p.exists_level_near_zero hcont (half_pos (sub_pos.2 ha'))
      have hevy : ∀ᶠ t in atTop, ∀ k, y t k ≤ η := by
        refine Filter.eventually_all.2 fun k => ?_
        have := (tendsto_pi_nhds.1 hy k).eventually (gt_mem_nhds hη0)
        exact this.mono fun t h => h.le
      obtain ⟨T₂', hT₂'⟩ := eventually_atTop.1 hevy
      set T₂ := max T₂' 0 with hT₂
      have hT₂0 : 0 ≤ T₂ := le_max_right _ _
      have hyη : ∀ s, T₂ ≤ s → ∀ k, y s k ≤ η := fun s hs' => hT₂' s ((le_max_left _ _).trans hs')
      have hη01 : η ∈ Icc (0 : ℝ) 1 := ⟨hη0.le, hη1⟩
      set ac := p.relaxRate (η, η, η) i j with hac
      have hac0 : 0 < ac := (hη i j).2
      have hexp2 : Tendsto (fun t => exp (-ac * (t - T₂))) atTop (𝓝 0) :=
        tendsto_exp_neg_mul_sub hac0
      filter_upwards [hexp2.eventually (gt_mem_nhds (half_pos (sub_pos.2 ha'))),
        eventually_ge_atTop T₂] with t h1 ht
      have h2 := hs.le_sub_relaxTarget hmono hη01 hT₂0 hyη ht i j
      have h3 : -1 ≤ z T₂ i j - p.relaxTarget (η, η, η) i j := by
        linarith [((hs.feasible T₂ hT₂0).2 i j).1,
          (p.relaxTarget_mem (c := (η, η, η)) (mem_cube_iff.2 ⟨hη01, hη01, hη01⟩) i j).2]
      have h4 : -exp (-ac * (t - T₂)) ≤
          exp (-ac * (t - T₂)) * (z T₂ i j - p.relaxTarget (η, η, η) i j) := by
        nlinarith [exp_pos (-ac * (t - T₂))]
      have h5 := (hη i j).1
      rw [abs_lt] at h5
      linarith
    · intro b' hb'
      filter_upwards [hexp.eventually (gt_mem_nhds (sub_pos.2 hb')), eventually_ge_atTop 0]
        with t h1 ht
      linarith [hzup t ht i j]

/-! ### Instability above the threshold -/

omit [DecidableEq ι] in
/-- The spectral radius of a matrix is finite. -/
private theorem spectralRadius_ne_top' (M : Matrix ι ι ℂ) : spectralRadius ℂ M ≠ ⊤ := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm M)

/-- An eigenvalue of a complex matrix has an eigenvector. -/
private theorem exists_eigenvector {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact ⟨x, hx.2, by simpa [Module.End.mem_eigenspace_iff] using hx.1⟩

/-- Above the threshold there are `q > 1` and `w ≥ 0`, `w ≠ 0`, with
`∑_j w_j M_jk ≥ q δ_k w_k` for every `k` (the moduli of an eigenvector of `(M V⁻¹)ᵀ` for an
eigenvalue of modulus `q`). -/
private theorem exists_left_superEigenvector (hR : 1 < p.R0) :
    ∃ (q : ℝ) (w : ι → ℝ), 1 < q ∧ (∀ k, 0 ≤ w k) ∧ w ≠ 0 ∧
      ∀ k, q * (p.δ k * w k) ≤ ∑ j, w j * p.infectionMatrix j k := by
  set K : Matrix ι ι ℝ := of fun k j => p.infectionMatrix j k / p.δ k with hK
  have hK0 : ∀ k j, 0 ≤ K k j := fun k j =>
    div_nonneg (p.infectionMatrix_nonneg j k) (p.δ_pos k).le
  have hKT : p.infectionMatrix * (diagonal p.δ)⁻¹ = Kᵀ := by
    rw [inv_diagonal_of_pos p.δ_pos]
    ext i j
    simp [K, mul_diagonal, div_eq_mul_inv]
  have hρ : 1 < spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
    have h := hR
    unfold R0 NextGenerationMatrix.R0 at h
    rw [hKT, transpose_map] at h
    have hT : spectralRadius ℂ (K.map (algebraMap ℝ ℂ))ᵀ =
        spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
      simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_transpose]
    rw [hT, ← ENNReal.toReal_one,
      ENNReal.toReal_lt_toReal ENNReal.one_ne_top (spectralRadius_ne_top' _)] at h
    exact h
  obtain ⟨ν, hν, hν1⟩ : ∃ ν ∈ spectrum ℂ (K.map (algebraMap ℝ ℂ)), 1 < ‖ν‖ := by
    by_contra hno
    push Not at hno
    refine absurd hρ (not_lt.2 ?_)
    refine iSup₂_le fun k hk => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hk
    rcases hk with hk | rfl
    · exact_mod_cast hno k hk
    · simp
  obtain ⟨x, hx0, hx⟩ := exists_eigenvector hν
  refine ⟨‖ν‖, fun k => ‖x k‖, hν1, fun k => norm_nonneg _, ?_, fun k => ?_⟩
  · intro h
    apply hx0
    funext k
    simpa using congr_fun h k
  · have hk := congr_fun hx k
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
    have h1 : ‖ν‖ * ‖x k‖ ≤ ∑ j, K k j * ‖x j‖ := by
      calc ‖ν‖ * ‖x k‖ = ‖ν * x k‖ := (norm_mul _ _).symm
        _ = ‖∑ j, algebraMap ℝ ℂ (K k j) * x j‖ := by rw [← hk]
        _ ≤ ∑ j, ‖algebraMap ℝ ℂ (K k j) * x j‖ := norm_sum_le _ _
        _ = ∑ j, K k j * ‖x j‖ := Finset.sum_congr rfl fun j _ => by
            rw [norm_mul, Complex.coe_algebraMap, Complex.norm_real,
              Real.norm_of_nonneg (hK0 k j)]
    have h2 : ∑ j, K k j * ‖x j‖ = (∑ j, ‖x j‖ * p.infectionMatrix j k) / p.δ k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [K, of_apply]; ring
    rw [h2, le_div_iff₀ (p.δ_pos k)] at h1
    linarith

/-- **Solutions of the multigroup adaptive NIMFA model escape the disease-free equilibrium when
`R₀ > 1`.** Let `p` be parameters of the model (`Params`) with at least one community, and let
`R₀ = ρ(M V⁻¹)` with `M_ij = β_ij z^DFE_ij` and `V = diag(δ_i)` (`Params.R0`) exceed `1`. Then
there is `ε > 0` such that every solution `(y, z)` (`Params.IsSolution`) with `y_i(0) > 0` for
every community `i` has `‖y(t)‖ ≥ ε` or `‖z(t) - z^DFE‖ ≥ ε` (sup norms) at some time `t ≥ 0`.
No regularity of the awareness functions is assumed.

Derived here, not stated in the source: Corollary 4 of M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states that "the DFE is
locally (hence, globally) unstable when `R₀ > 1`"; it does not state this uniform escape. -/
theorem exists_escape [Nonempty ι] (hR : 1 < p.R0) :
    ∃ ε > 0, ∀ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z → (∀ i, 0 < y 0 i) →
      ∃ t, 0 ≤ t ∧ (ε ≤ ‖y t‖ ∨ ε ≤ ‖z t - p.zDFE‖) := by
  obtain ⟨q, w, hq, hw0, hwne, hw⟩ := p.exists_left_superEigenvector hR
  obtain ⟨⟨i₁, j₁⟩, hm⟩ := Finite.exists_min fun ij : ι × ι =>
    if 0 < p.zDFE ij.1 ij.2 then p.zDFE ij.1 ij.2 else 1
  set m := if 0 < p.zDFE i₁ j₁ then p.zDFE i₁ j₁ else 1 with hm_def
  have hm0 : 0 < m := by
    rw [hm_def]
    split_ifs with h
    · exact h
    · exact one_pos
  have hmz : ∀ i j, 0 < p.zDFE i j → m ≤ p.zDFE i j := fun i j h => by
    have := hm (i, j)
    simp only [h, ↓reduceIte] at this
    exact this
  set θ := (1 - q⁻¹) / 3 with hθ
  have hq0 : 0 < q := one_pos.trans hq
  have hθ0 : 0 < θ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    rw [hθ]
    linarith
  have hθ1 : θ ≤ 1 / 3 := by
    have : 0 < q⁻¹ := inv_pos.2 hq0
    rw [hθ]
    linarith
  -- `(1 - θ)² q - 1 ≥ (q - 1) / 3`
  have hgain : (q - 1) / 3 ≤ (1 - θ) ^ 2 * q - 1 := by
    have h1 : (1 - 2 * θ) * q = (q + 2) / 3 := by
      rw [hθ]
      field_simp
      ring
    nlinarith [sq_nonneg θ]
  set ε := θ * min m 1 with hε
  have hε0 : 0 < ε := mul_pos hθ0 (lt_min hm0 one_pos)
  have hεθ : ε ≤ θ := by
    have := mul_le_mul_of_nonneg_left (min_le_right m 1) hθ0.le
    rw [mul_one] at this
    exact this
  refine ⟨ε, hε0, fun y z hs hpos => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨k₂, hk₂⟩ := Finite.exists_min p.δ
  set δmin := p.δ k₂ with hδmin
  have hδmin0 : 0 < δmin := p.δ_pos k₂
  set σ := (q - 1) / 3 * δmin with hσ
  have hσ0 : 0 < σ := mul_pos (by linarith) hδmin0
  set L : ℝ → ℝ := fun s => ∑ k, w k * y s k with hL
  -- bounds while the solution stays in the neighbourhood
  have hyε : ∀ s, 0 ≤ s → ∀ k, y s k < ε := fun s hs' k =>
    (le_abs_self _).trans_lt ((norm_le_pi_norm (y s) k).trans_lt (hcon s hs').1)
  have hzθ : ∀ s, 0 ≤ s → ∀ i j, (1 - θ) * p.zDFE i j ≤ z s i j := fun s hs' i j => by
    have h1 : |z s i j - p.zDFE i j| < ε :=
      (norm_le_pi_norm ((z s - p.zDFE) i) j).trans_lt
        ((norm_le_pi_norm (z s - p.zDFE) i).trans_lt (hcon s hs').2)
    rw [abs_lt] at h1
    rcases (p.zDFE_nonneg i j).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact ((hs.feasible s hs').2 i j).1
    · have h2 : ε ≤ θ * p.zDFE i j :=
        (mul_le_mul_of_nonneg_left (min_le_left m 1) hθ0.le).trans
          (mul_le_mul_of_nonneg_left (hmz i j h) hθ0.le)
      linarith
  have hgrow : ∀ s, 0 ≤ s → σ * L s ≤ ∑ k, w k * p.prevalenceRate (y s) (z s) k := by
    intro s hs'
    have hfeas := hs.feasible s hs'
    have hy0 : ∀ k, 0 ≤ y s k := fun k => (hfeas.1 k).1
    have hβ := p.β_irreducible.nonneg
    have step : ∀ i, -(p.δ i * y s i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y s j ≤
        p.prevalenceRate (y s) (z s) i := by
      intro i
      have hS : (1 - θ) * ∑ j, p.infectionMatrix i j * y s j ≤ ∑ j, p.β i j * y s j * z s i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (hzθ s hs' i j) (mul_nonneg (hβ i j) (hy0 j))
        simp only [infectionMatrix, of_apply]
        nlinarith
      have hS0 : 0 ≤ ∑ j, p.β i j * y s j * z s i j := Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hβ i j) (hy0 j)) (hfeas.2 i j).1
      have h1y : 1 - θ ≤ 1 - y s i := by linarith [hyε s hs' i]
      have h1θ : 0 ≤ 1 - θ := by linarith
      have h2 : (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y s j ≤
          (1 - θ) * ∑ j, p.β i j * y s j * z s i j := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hS h1θ
      have h3 := mul_le_mul_of_nonneg_right h1y hS0
      simp only [prevalenceRate]
      linarith
    have hsum : ∑ i, w i * (-(p.δ i * y s i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y s j) =
        ∑ k, y s k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) := by
      have h1 : ∑ i, w i * (-(p.δ i * y s i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y s j) =
          ∑ i, -(p.δ i * w i * y s i) +
            (1 - θ) ^ 2 * ∑ i, w i * ∑ j, p.infectionMatrix i j * y s j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 := sum_mul_sum_swap w (y s) p.infectionMatrix
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hterm : ∀ k, σ * (w k * y s k) ≤
        y s k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) := by
      intro k
      have h1 := hw k
      have h2 : ((1 - θ) ^ 2 * q - 1) * (p.δ k * w k) ≤
          -(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - θ))]
      have h3 : σ * w k ≤ ((1 - θ) ^ 2 * q - 1) * (p.δ k * w k) := by
        rw [hσ]
        have h4 : (q - 1) / 3 * δmin * w k ≤ (q - 1) / 3 * (p.δ k * w k) := by
          have := mul_le_mul_of_nonneg_right (hk₂ k) (hw0 k)
          nlinarith [this]
        have h5 : (q - 1) / 3 * (p.δ k * w k) ≤ ((1 - θ) ^ 2 * q - 1) * (p.δ k * w k) :=
          mul_le_mul_of_nonneg_right hgain (mul_nonneg (p.δ_pos k).le (hw0 k))
        linarith
      have := mul_le_mul_of_nonneg_left (h3.trans h2) (hy0 k)
      nlinarith [this]
    calc σ * L s = ∑ k, σ * (w k * y s k) := by rw [hL, Finset.mul_sum]
      _ ≤ ∑ k, y s k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ∑ i, w i * (-(p.δ i * y s i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y s j) :=
          hsum.symm
      _ ≤ ∑ i, w i * p.prevalenceRate (y s) (z s) i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hw0 i)
  -- `L` grows exponentially from a positive value but stays bounded
  have hL0 : 0 < L 0 := by
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra h
      push Not at h
      exact hwne (funext h)
    have hwk : 0 < w k := lt_of_le_of_ne (hw0 k) (Ne.symm hk)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw0 j) ((hs.feasible 0 le_rfl).1 j).1)
      ⟨k, Finset.mem_univ _, mul_pos hwk (hpos k)⟩
  set W := ∑ k, w k with hW
  have hLbd : ∀ s, 0 ≤ s → L s ≤ ε * W := fun s hs' => by
    rw [hL, hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      nlinarith [mul_le_mul_of_nonneg_left (hyε s hs' k).le (hw0 k)]
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ => hw0 k
  set t := ε * W / (σ * L 0) with ht
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hε0.le hW0) (mul_pos hσ0 hL0).le
  have hexp := exp_mul_sub_le (u := L) (u' := fun s => ∑ k, w k * p.prevalenceRate (y s) (z s) k)
    (a := -σ) le_rfl (fun s hs' => hs.hasDerivWithinAt_sum w hs')
    (fun s hs' => by have := hgrow s hs'; linarith) ht0
  have h1 : -(-σ) * (t - 0) = ε * W / L 0 := by
    rw [ht, sub_zero, neg_neg]
    field_simp
  rw [h1] at hexp
  have h2 : L 0 * (ε * W / L 0 + 1) ≤ L 0 * exp (ε * W / L 0) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (ε * W / L 0)]) hL0.le
  have h3 : L 0 * (ε * W / L 0 + 1) = ε * W + L 0 := by field_simp
  have h4 := hLbd t ht0
  rw [mul_comm] at hexp
  linarith

/-- **Instability of the disease-free equilibrium of the multigroup adaptive NIMFA model when
`R₀ > 1` and solutions exist.** Let `p` be parameters of the model (`Params`) with at least one
community, with `R₀ = ρ(M V⁻¹)` (`Params.R0`) exceeding `1`, and suppose that every feasible state
`(y₀, z₀)` (`IsFeasible`) is the initial state of some solution (`Params.IsSolution`). Then the
disease-free equilibrium is not Lyapunov stable (`Params.IsStableDFE`). No regularity of the
awareness functions is assumed; the proof uses the uniform escape of `Params.exists_escape`.

Derived here, not stated in the source: Corollary 4 of M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states that "the DFE is
locally (hence, globally) unstable when `R₀ > 1`", for the source's model; this form, with the
existence of solutions as a hypothesis in place of twice continuously differentiable awareness
functions (item 6 of `reproductionNumber_and_equilibria`), is ours. -/
theorem not_isStableDFE [Nonempty ι] (hR : 1 < p.R0)
    (hex : ∀ (y₀ : ι → ℝ) (z₀ : ι → ι → ℝ), IsFeasible y₀ z₀ →
      ∃ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z ∧ y 0 = y₀ ∧ z 0 = z₀) :
    ¬ p.IsStableDFE := by
  obtain ⟨ε, hε, hesc⟩ := p.exists_escape hR
  intro hst
  obtain ⟨η, hη, hηε⟩ := hst ε hε
  set c := min (η / 2) 1 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := min_le_right _ _
  obtain ⟨y, z, hs, hy0, hz0⟩ := hex (fun _ => c) p.zDFE
    ⟨fun _ => ⟨hc0.le, hc1⟩, fun i j => ⟨p.zDFE_nonneg i j, p.zDFE_le_one i j⟩⟩
  obtain ⟨t, ht, hesc'⟩ := hesc y z hs (fun i => by rw [hy0]; exact hc0)
  have hy0n : ‖y 0‖ < η := by
    rw [hy0, pi_norm_lt_iff hη]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos hc0]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  have hz0n : ‖z 0 - p.zDFE‖ < η := by rw [hz0, sub_self, norm_zero]; exact hη
  have := hηε y z hs hy0n hz0n t ht
  rcases hesc' with h | h
  · linarith [this.1]
  · linarith [this.2]

-- The right-hand sides of the model on the flattened state space `ι ⊕ ι × ι → ℝ`.
private noncomputable def flatField (x : ι ⊕ ι × ι → ℝ) : ι ⊕ ι × ι → ℝ :=
  Sum.elim
    (fun i => p.prevalenceRate (fun k => x (Sum.inl k)) (fun k l => x (Sum.inr (k, l))) i)
    (fun ij => p.linkRate (fun k => x (Sum.inl k)) (fun k l => x (Sum.inr (k, l))) ij.1 ij.2)

omit [DecidableEq ι] in
-- With awareness functions `C¹` on `[0, 1]³`, the flattened field is `C¹` on the feasible box.
private theorem contDiffOn_flatField
    (hC : ∀ i j, ContDiffOn ℝ 1 (p.fbr i j) (Icc 0 1) ∧ ContDiffOn ℝ 1 (p.fcr i j) (Icc 0 1)) :
    ContDiffOn ℝ 1 p.flatField (Icc 0 1) := by
  have hmaps : ∀ i j, MapsTo (fun x : ι ⊕ ι × ι → ℝ => awareness (fun k => x (Sum.inl k)) i j)
      (Icc 0 1) (Icc 0 1) := fun i j x hx =>
    awareness_mem_cube (fun m => ⟨hx.1 (Sum.inl m), hx.2 (Sum.inl m)⟩) i j
  have haw : ∀ i j,
      ContDiff ℝ 1 (fun x : ι ⊕ ι × ι → ℝ => awareness (fun k => x (Sum.inl k)) i j) := by
    intro i j
    unfold awareness
    fun_prop
  refine contDiffOn_pi.2 fun k => ?_
  cases k with
  | inl i =>
    simp only [flatField, Sum.elim_inl, prevalenceRate]
    exact ContDiff.contDiffOn (by fun_prop)
  | inr ij =>
    have h1 : ContDiffOn ℝ 1
        (fun x : ι ⊕ ι × ι → ℝ => p.fbr ij.1 ij.2 (awareness (fun k => x (Sum.inl k)) ij.1 ij.2))
        (Icc 0 1) := (hC ij.1 ij.2).1.comp (haw ij.1 ij.2).contDiffOn (hmaps ij.1 ij.2)
    have h2 : ContDiffOn ℝ 1
        (fun x : ι ⊕ ι × ι → ℝ => p.fcr ij.1 ij.2 (awareness (fun k => x (Sum.inl k)) ij.1 ij.2))
        (Icc 0 1) := (hC ij.1 ij.2).2.comp (haw ij.1 ij.2).contDiffOn (hmaps ij.1 ij.2)
    have hz : ContDiffOn ℝ 1 (fun x : ι ⊕ ι × ι → ℝ => x (Sum.inr (ij.1, ij.2))) (Icc 0 1) :=
      ContDiff.contDiffOn (by fun_prop)
    simp only [flatField, Sum.elim_inr, linkRate]
    exact ((contDiffOn_const.mul hz).mul h1).neg.add
      ((contDiffOn_const.mul (contDiffOn_const.sub hz)).mul h2)

omit [DecidableEq ι] in
-- The flattened field points into the feasible box on its faces.
private theorem flatField_inward : ∀ x ∈ Icc (0 : ι ⊕ ι × ι → ℝ) 1, ∀ k,
    (x k = (0 : ι ⊕ ι × ι → ℝ) k → 0 ≤ p.flatField x k) ∧
      (x k = (1 : ι ⊕ ι × ι → ℝ) k → p.flatField x k ≤ 0) := by
  intro x hx k
  have h0 : ∀ m, 0 ≤ x m := fun m => hx.1 m
  have h1 : ∀ m, x m ≤ 1 := fun m => hx.2 m
  cases k with
  | inl i =>
    simp only [flatField, Sum.elim_inl, prevalenceRate, Pi.zero_apply, Pi.one_apply]
    constructor
    · intro hxi
      rw [hxi]
      simp only [mul_zero, neg_zero, sub_zero, one_mul, zero_add]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (p.β_irreducible.nonneg i j) (h0 _)) (h0 _)
    · intro hxi
      rw [hxi]
      simp only [mul_one, sub_self, zero_mul, add_zero]
      exact neg_nonpos.2 (p.δ_pos i).le
  | inr ij =>
    have hc := awareness_mem_cube (fun m => ⟨h0 (Sum.inl m), h1 (Sum.inl m)⟩) ij.1 ij.2
    have hbr := p.fbr_nonneg ij.1 ij.2 _ hc
    have hcr := p.fcr_nonneg ij.1 ij.2 _ hc
    simp only [flatField, Sum.elim_inr, linkRate, Pi.zero_apply, Pi.one_apply]
    constructor
    · intro hxi
      rw [hxi]
      simp only [mul_zero, zero_mul, neg_zero, sub_zero, mul_one, zero_add]
      exact mul_nonneg (p.ξ_pos _ _).le hcr
    · intro hxi
      rw [hxi]
      simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero]
      exact neg_nonpos.2 (mul_nonneg (p.ζ_pos _ _).le hbr)

omit [DecidableEq ι] in
-- With awareness functions `C²` on `[0, 1]³`, every feasible state starts a solution.
private theorem exists_solution_of_contDiffOn
    (hC : ∀ i j, ContDiffOn ℝ 2 (p.fbr i j) (Icc 0 1) ∧ ContDiffOn ℝ 2 (p.fcr i j) (Icc 0 1))
    (y₀ : ι → ℝ) (z₀ : ι → ι → ℝ) (h₀ : IsFeasible y₀ z₀) :
    ∃ (y : ℝ → ι → ℝ) (z : ℝ → ι → ι → ℝ), p.IsSolution y z ∧ y 0 = y₀ ∧ z 0 = z₀ := by
  have hC1 : ∀ i j, ContDiffOn ℝ 1 (p.fbr i j) (Icc 0 1) ∧ ContDiffOn ℝ 1 (p.fcr i j) (Icc 0 1) :=
    fun i j => ⟨(hC i j).1.of_le (by norm_num), (hC i j).2.of_le (by norm_num)⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : ι ⊕ ι × ι → ℝ) 1))
    (ContDiffOn.locallyLipschitzOn (convex_Icc 0 1) (p.contDiffOn_flatField hC1))
  set x₀ : ι ⊕ ι × ι → ℝ := Sum.elim y₀ fun ij => z₀ ij.1 ij.2 with hx₀
  have hx₀m : x₀ ∈ Icc (0 : ι ⊕ ι × ι → ℝ) 1 := by
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> cases k with
      | inl i => simp [hx₀, (h₀.1 i).1, (h₀.1 i).2]
      | inr ij => simp [hx₀, (h₀.2 ij.1 ij.2).1, (h₀.2 ij.1 ij.2).2]
  obtain ⟨x, hx0, hxbox, hx⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    zero_le_one hK p.flatField_inward 0 hx₀m
  refine ⟨fun t i => x t (Sum.inl i), fun t i j => x t (Sum.inr (i, j)), ⟨fun t ht => ⟨fun i =>
    ⟨(hxbox t ht).1 _, (hxbox t ht).2 _⟩, fun i j => ⟨(hxbox t ht).1 _, (hxbox t ht).2 _⟩⟩,
    fun t ht i => ?_, fun t ht i j => ?_⟩, ?_, ?_⟩
  · exact (hasDerivAt_pi.1 (hx t ht) (Sum.inl i)).hasDerivWithinAt
  · exact (hasDerivAt_pi.1 (hx t ht) (Sum.inr (i, j))).hasDerivWithinAt
  · funext i
    simp [hx0, hx₀]
  · funext i j
    simp [hx0, hx₀]

/-! ### Endemic equilibria -/

/-- The link densities at which the link-density equations vanish at prevalences `y`. -/
private noncomputable def zeq (y : ι → ℝ) (i j : ι) : ℝ := p.relaxTarget (awareness y i j) i j

/-- The prevalence right-hand sides with the link densities at their equilibrium values. -/
private noncomputable def eqField (y : ι → ℝ) : ι → ℝ :=
  fun i => p.prevalenceRate y (p.zeq y) i

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_box_iff {y : ι → ℝ} : y ∈ Icc (0 : ι → ℝ) 1 ↔ ∀ i, y i ∈ Icc (0 : ℝ) 1 := by
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

omit [DecidableEq ι] in
private theorem relaxRate_awareness_pos
    (hpos : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < p.fcr i j x)
    {y : ι → ℝ} (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (i j : ι) :
    0 < p.relaxRate (awareness y i j) i j := by
  have hc := awareness_mem_cube hy i j
  exact add_pos_of_nonneg_of_pos (mul_nonneg (p.ζ_pos i j).le (p.fbr_nonneg i j _ hc))
    (mul_pos (p.ξ_pos i j) (hpos i j _ hc))

omit [DecidableEq ι] in
private theorem zeq_pos (hpos : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < p.fcr i j x)
    {y : ι → ℝ} (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (i j : ι) : 0 < p.zeq y i j :=
  div_pos (mul_pos (p.ξ_pos i j) (hpos i j _ (awareness_mem_cube hy i j)))
    (p.relaxRate_awareness_pos hpos hy i j)

omit [DecidableEq ι] in
private theorem zeq_mem {y : ι → ℝ} (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (i j : ι) :
    p.zeq y i j ∈ Icc (0 : ℝ) 1 :=
  p.relaxTarget_mem (awareness_mem_cube hy i j) i j

omit [DecidableEq ι] in
private theorem linkRate_zeq {y : ι → ℝ} (hy : ∀ k, y k ∈ Icc (0 : ℝ) 1) (i j : ι) :
    p.linkRate y (p.zeq y) i j = 0 := by
  have key := p.relaxRate_mul_relaxTarget (awareness_mem_cube hy i j) i j
  unfold linkRate
  unfold relaxRate at key
  unfold zeq
  linear_combination -key

omit [DecidableEq ι] in
private theorem continuous_awareness (i j : ι) : Continuous fun y : ι → ℝ => awareness y i j := by
  unfold awareness
  fun_prop

omit [DecidableEq ι] in
private theorem continuousOn_eqField
    (hcont : ∀ i j, ContinuousOn (p.fbr i j) (Icc 0 1) ∧ ContinuousOn (p.fcr i j) (Icc 0 1))
    (hpos : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < p.fcr i j x) :
    ContinuousOn p.eqField (Icc (0 : ι → ℝ) 1) := by
  have hmaps : ∀ i j, MapsTo (fun y : ι → ℝ => awareness y i j) (Icc (0 : ι → ℝ) 1)
      (Icc (0 : ℝ × ℝ × ℝ) 1) := fun i j y hy => awareness_mem_cube (mem_box_iff.1 hy) i j
  have hzeq : ∀ i j, ContinuousOn (fun y => p.zeq y i j) (Icc (0 : ι → ℝ) 1) := by
    intro i j
    have hf : ContinuousOn (fun y => p.fbr i j (awareness y i j)) (Icc (0 : ι → ℝ) 1) :=
      (hcont i j).1.comp (continuous_awareness i j).continuousOn (hmaps i j)
    have hc : ContinuousOn (fun y => p.fcr i j (awareness y i j)) (Icc (0 : ι → ℝ) 1) :=
      (hcont i j).2.comp (continuous_awareness i j).continuousOn (hmaps i j)
    have hr : ContinuousOn (fun y => p.relaxRate (awareness y i j) i j) (Icc (0 : ι → ℝ) 1) :=
      (hf.const_smul (p.ζ i j)).add (hc.const_smul (p.ξ i j))
    exact (hc.const_smul (p.ξ i j)).div hr fun y hy =>
      (p.relaxRate_awareness_pos hpos (mem_box_iff.1 hy) i j).ne'
  refine continuousOn_pi.2 fun i => ?_
  unfold eqField prevalenceRate
  refine ((continuous_apply i).continuousOn.const_smul (p.δ i)).neg.add ?_
  refine (continuous_const.sub (continuous_apply i)).continuousOn.mul ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).continuousOn.const_smul (p.β i j)).mul (hzeq i j)

omit [Fintype ι] [DecidableEq ι] in
/-- Irreducibility depends only on the pattern of positive entries. -/
private theorem isIrreducible_of_pos_iff {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < B i j ↔ 0 < A i j) : B.IsIrreducible := by
  have hq : toQuiver B = toQuiver A := by
    simp only [toQuiver, h]
  exact ⟨hB, hq ▸ hA.connected⟩

/-- **Endemic equilibrium of the multigroup adaptive NIMFA model when `R₀ > 1`, for continuous
awareness and positive link creation.** Let `p` be parameters of the model (`Params`) with at
least one community. If every `f^br_ij` and every `f^cr_ij` is continuous on `[0, 1]³`, every
`f^cr_ij` is positive on `[0, 1]³`, and `R₀ = ρ(M V⁻¹)` (`Params.R0`) exceeds `1`, then there is
an equilibrium `(y, z)` (`Params.IsEquilibrium`) with every prevalence `y_i > 0`.

This is our derivation, not a statement of the source. M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), state as their Conjecture 6
that the model admits an equilibrium with every prevalence positive whenever `R₀ > 1`; this
theorem proves it under continuity and positive link creation. As stated, the conjecture fails:
the parameters `paramsC` of the test file meet the source's standing assumptions (nonnegative
rates and awareness functions, an irreducible infection matrix, non-decreasing `f^br_ij` and
non-increasing `f^cr_ij`, here also continuous) and have `R₀ > 1`, but no equilibrium with every
prevalence positive. -/
theorem exists_endemic_of_one_lt_R0 [Nonempty ι]
    (hcont : ∀ i j, ContinuousOn (p.fbr i j) (Icc 0 1) ∧ ContinuousOn (p.fcr i j) (Icc 0 1))
    (hpos : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < p.fcr i j x) (hR : 1 < p.R0) :
    ∃ (y : ι → ℝ) (z : ι → ι → ℝ), p.IsEquilibrium y z ∧ ∀ i, 0 < y i := by
  have hβ := p.β_irreducible.nonneg
  have hz0 : ∀ i j, 0 < p.zDFE i j := fun i j =>
    div_pos (mul_pos (p.ξ_pos i j) (hpos i j 0 zero_mem_cube)) (p.rate_pos i j)
  have hMirr : p.infectionMatrix.IsIrreducible :=
    isIrreducible_of_pos_iff p.β_irreducible p.infectionMatrix_nonneg fun i j => by
      simp only [infectionMatrix, of_apply]
      exact mul_pos_iff_of_pos_right (hz0 i j)
  obtain ⟨r, w, hRr, hw, hcol⟩ := LevinsNetwork.exists_perron_left hMirr p.δ_pos
  have hr : 1 < r := lt_of_lt_of_le hR hRr
  set θ := (1 - r⁻¹) / 3 with hθ
  have hr0 : 0 < r := one_pos.trans hr
  have hθ0 : 0 < θ := by
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    rw [hθ]
    linarith
  have hθ1 : θ ≤ 1 / 3 := by
    have : 0 < r⁻¹ := inv_pos.2 hr0
    rw [hθ]
    linarith
  have hgain : 1 ≤ (1 - θ) ^ 2 * r := by
    have h1 : (1 - 2 * θ) * r = (r + 2) / 3 := by
      rw [hθ]
      field_simp
      ring
    nlinarith [sq_nonneg θ]
  -- the equilibrium link densities stay above `(1 - θ) z^DFE` near zero prevalence
  obtain ⟨η, hη0, hηP⟩ : ∃ η > 0, ∀ y : ι → ℝ, (∀ k, y k ∈ Icc (0 : ℝ) 1) → (∀ k, y k < η) →
      ∀ i j, (1 - θ) * p.zDFE i j ≤ p.zeq y i j := by
    have hev : ∀ i j, ∀ᶠ y in 𝓝[Icc (0 : ι → ℝ) 1] 0, (1 - θ) * p.zDFE i j < p.zeq y i j := by
      intro i j
      have hmaps : MapsTo (fun y : ι → ℝ => awareness y i j) (Icc (0 : ι → ℝ) 1)
          (Icc (0 : ℝ × ℝ × ℝ) 1) := fun y hy => awareness_mem_cube (mem_box_iff.1 hy) i j
      have h0box : (0 : ι → ℝ) ∈ Icc (0 : ι → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hf : ContinuousWithinAt (fun y => p.fbr i j (awareness y i j)) (Icc (0 : ι → ℝ) 1) 0 :=
        ((hcont i j).1.comp (continuous_awareness i j).continuousOn hmaps) 0 h0box
      have hc : ContinuousWithinAt (fun y => p.fcr i j (awareness y i j)) (Icc (0 : ι → ℝ) 1) 0 :=
        ((hcont i j).2.comp (continuous_awareness i j).continuousOn hmaps) 0 h0box
      have hrr : ContinuousWithinAt (fun y => p.relaxRate (awareness y i j) i j)
          (Icc (0 : ι → ℝ) 1) 0 := (hf.const_smul (p.ζ i j)).add (hc.const_smul (p.ξ i j))
      have hne : p.relaxRate (awareness (0 : ι → ℝ) i j) i j ≠ 0 :=
        (p.relaxRate_awareness_pos hpos (fun _ => ⟨le_rfl, zero_le_one⟩) i j).ne'
      have ht : ContinuousWithinAt (fun y => p.zeq y i j) (Icc (0 : ι → ℝ) 1) 0 :=
        (hc.const_smul (p.ξ i j)).div hrr hne
      have h0 : p.zeq 0 i j = p.zDFE i j := by
        simp only [zeq, awareness_zero]
        rfl
      have hlt : (1 - θ) * p.zDFE i j < p.zDFE i j := by nlinarith [hz0 i j]
      exact ht.tendsto.eventually (lt_mem_nhds (h0 ▸ hlt))
    have hall := Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hev i)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
    obtain ⟨ε, hε, hεP⟩ := hall
    refine ⟨ε, hε, fun y hy hyε i j => (hεP ?_ (mem_box_iff.2 hy) i j).le⟩
    rw [dist_zero_right, pi_norm_lt_iff hε]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hy k).1]
    exact hyε k
  set η' := min η θ with hη'
  have hη'0 : 0 < η' := lt_min hη0 hθ0
  have hη'θ : η' ≤ θ := min_le_right _ _
  -- near zero prevalence the weighted field points away from `0`
  have hGnear : ∀ y : ι → ℝ, (∀ k, y k ∈ Icc (0 : ℝ) 1) → (∀ k, y k < η') →
      0 ≤ ∑ i, w i * p.eqField y i := by
    intro y hy hyη
    have hy0 : ∀ k, 0 ≤ y k := fun k => (hy k).1
    have step : ∀ i, -(p.δ i * y i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y j ≤
        p.eqField y i := by
      intro i
      have hS : (1 - θ) * ∑ j, p.infectionMatrix i j * y j ≤ ∑ j, p.β i j * y j * p.zeq y i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left
          (hηP y hy (fun k => (hyη k).trans_le (min_le_left _ _)) i j)
          (mul_nonneg (hβ i j) (hy0 j))
        simp only [infectionMatrix, of_apply]
        nlinarith
      have hS0 : 0 ≤ ∑ j, p.β i j * y j * p.zeq y i j := Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hβ i j) (hy0 j)) (p.zeq_mem hy i j).1
      have h1y : 1 - θ ≤ 1 - y i := by linarith [hyη i]
      have h1θ : 0 ≤ 1 - θ := by linarith
      have h2 : (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y j ≤
          (1 - θ) * ∑ j, p.β i j * y j * p.zeq y i j := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hS h1θ
      have h3 := mul_le_mul_of_nonneg_right h1y hS0
      simp only [eqField, prevalenceRate]
      linarith
    have hsum : ∑ i, w i * (-(p.δ i * y i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y j) =
        ∑ k, y k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) := by
      have h1 : ∑ i, w i * (-(p.δ i * y i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y j) =
          ∑ i, -(p.δ i * w i * y i) +
            (1 - θ) ^ 2 * ∑ i, w i * ∑ j, p.infectionMatrix i j * y j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 := sum_mul_sum_swap w y p.infectionMatrix
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hterm : ∀ k,
        0 ≤ y k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) := by
      intro k
      refine mul_nonneg (hy0 k) ?_
      rw [hcol k]
      have h1 : 0 ≤ p.δ k * w k := mul_nonneg (p.δ_pos k).le (hw k).le
      nlinarith [mul_le_mul_of_nonneg_right hgain h1]
    calc (0 : ℝ) ≤ ∑ k, y k * (-(p.δ k * w k) + (1 - θ) ^ 2 * ∑ j, w j * p.infectionMatrix j k) :=
          Finset.sum_nonneg fun k _ => hterm k
      _ = ∑ i, w i * (-(p.δ i * y i) + (1 - θ) ^ 2 * ∑ j, p.infectionMatrix i j * y j) := hsum.symm
      _ ≤ ∑ i, w i * p.eqField y i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hw i).le
  -- the compact convex set `K` and the map `T y = y + h G(y)`
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min w
  have hwmin : 0 < w k₀ := hw k₀
  set ε := w k₀ * η' / 4 with hε
  have hε0 : 0 < ε := by positivity
  set W := ∑ k, w k with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun k _ => (hw k).le
  set Gm := ∑ i, p.δ i + ∑ i, ∑ j, p.β i j with hGm
  have hδle : ∀ i, p.δ i ≤ ∑ i, p.δ i := fun i =>
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => (p.δ_pos k).le) (Finset.mem_univ i)
  have hβle : ∀ i, ∑ j, p.β i j ≤ ∑ i, ∑ j, p.β i j := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, p.β i j)
      (fun k _ => Finset.sum_nonneg fun j _ => hβ k j) (Finset.mem_univ i)
  have hGm0 : 0 ≤ Gm := add_nonneg (Finset.sum_nonneg fun k _ => (p.δ_pos k).le)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hβ i j)
  -- bounds on the infection term on the box
  have hSbd : ∀ y : ι → ℝ, (∀ k, y k ∈ Icc (0 : ℝ) 1) → ∀ i,
      0 ≤ ∑ j, p.β i j * y j * p.zeq y i j ∧ p.δ i + ∑ j, p.β i j * y j * p.zeq y i j ≤ Gm := by
    intro y hy i
    refine ⟨Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hβ i j) (hy j).1) (p.zeq_mem hy i j).1, ?_⟩
    have h1 : ∑ j, p.β i j * y j * p.zeq y i j ≤ ∑ j, p.β i j :=
      Finset.sum_le_sum fun j _ => by
        have h2 := mul_le_mul (hy j).2 (p.zeq_mem hy i j).2 (p.zeq_mem hy i j).1 zero_le_one
        have h3 := mul_le_mul_of_nonneg_left h2 (hβ i j)
        nlinarith
    linarith [hδle i, hβle i]
  set h := min (1 / (Gm + 1)) (ε / (W * Gm + 1)) with hh
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  have hhG : h * Gm ≤ 1 := by
    have h1 : h ≤ 1 / (Gm + 1) := min_le_left _ _
    have h2 : h * Gm ≤ 1 / (Gm + 1) * Gm := mul_le_mul_of_nonneg_right h1 hGm0
    have h3 : 1 / (Gm + 1) * Gm ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
    linarith
  have hhW : h * (W * Gm) ≤ ε := by
    have h1 : h ≤ ε / (W * Gm + 1) := min_le_right _ _
    have h2 : h * (W * Gm) ≤ ε / (W * Gm + 1) * (W * Gm) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hW0 hGm0)
    have h3 : ε / (W * Gm + 1) * (W * Gm) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hW0 hGm0]
    linarith
  set K : Set (ι → ℝ) := Icc 0 1 ∩ {y | ε ≤ ∑ i, w i * y i} with hK
  set T : (ι → ℝ) → ι → ℝ := fun y => y + h • p.eqField y with hT
  have hKc : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter ?_) inter_subset_left
    exact isClosed_le continuous_const
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  have hKcv : Convex ℝ K := by
    refine (convex_Icc 0 1).inter (convex_halfSpace_ge ?_ ε)
    exact { map_add := fun x y => by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring }
  have hKne : K.Nonempty := by
    refine ⟨fun _ => 1, ⟨⟨fun _ => zero_le_one, fun _ => le_rfl⟩, ?_⟩⟩
    simp only [mem_ofPred_eq, mul_one]
    have h1 : ε ≤ w k₀ := by
      rw [hε]
      have : η' ≤ 1 := hη'θ.trans (by linarith)
      nlinarith
    exact h1.trans (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => (hw k).le)
      (Finset.mem_univ k₀))
  have hTc : ContinuousOn T K := by
    refine continuousOn_id.add (ContinuousOn.const_smul ?_ h)
    exact (p.continuousOn_eqField hcont hpos).mono inter_subset_left
  have hTK : MapsTo T K K := by
    intro y hy
    have hyb := mem_box_iff.1 hy.1
    have hy0 : ∀ k, 0 ≤ y k := fun k => (hyb k).1
    refine ⟨mem_box_iff.2 fun i => ?_, ?_⟩
    · obtain ⟨hS0, hSG⟩ := hSbd y hyb i
      set S := ∑ j, p.β i j * y j * p.zeq y i j with hS
      have hTi : T y i = y i * (1 - h * (p.δ i + S)) + h * S := by
        simp only [hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eqField, prevalenceRate, ← hS]
        ring
      have hcoef : 0 ≤ 1 - h * (p.δ i + S) := by
        have := mul_le_mul_of_nonneg_left hSG hh0.le
        linarith
      rw [hTi]
      constructor
      · exact add_nonneg (mul_nonneg (hy0 i) hcoef) (mul_nonneg hh0.le hS0)
      · have := mul_le_mul_of_nonneg_right (hyb i).2 hcoef
        nlinarith [mul_pos hh0 (p.δ_pos i)]
    · change ε ≤ ∑ i, w i * T y i
      have hTsum : ∑ i, w i * T y i = ∑ i, w i * y i + h * ∑ i, w i * p.eqField y i := by
        simp only [hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hTsum]
      have hyK : ε ≤ ∑ i, w i * y i := hy.2
      rcases le_or_gt (∑ i, w i * y i) (2 * ε) with hsmall | hbig
      · have hyη : ∀ k, y k < η' := by
          intro k
          have h1 : w k * y k ≤ ∑ i, w i * y i :=
            Finset.single_le_sum (f := fun i => w i * y i)
              (fun i _ => mul_nonneg (hw i).le (hy0 i)) (Finset.mem_univ k)
          have h2 : w k₀ * y k ≤ w k * y k := mul_le_mul_of_nonneg_right (hk₀ k) (hy0 k)
          have h3 : w k₀ * y k ≤ w k₀ * (η' / 2) := by
            have : 2 * ε = w k₀ * (η' / 2) := by rw [hε]; ring
            linarith
          have h4 : y k ≤ η' / 2 := le_of_mul_le_mul_left h3 hwmin
          linarith
        have := hGnear y hyb hyη
        nlinarith [mul_nonneg hh0.le this]
      · have hGlow : -(W * Gm) ≤ ∑ i, w i * p.eqField y i := by
          rw [hW, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨hS0, hSG⟩ := hSbd y hyb i
          have hG : -Gm ≤ p.eqField y i := by
            simp only [eqField, prevalenceRate]
            have h1 : p.δ i * y i ≤ p.δ i := by
              have := mul_le_mul_of_nonneg_left (hyb i).2 (p.δ_pos i).le
              linarith
            have h2 : 0 ≤ (1 - y i) * ∑ j, p.β i j * y j * p.zeq y i j :=
              mul_nonneg (sub_nonneg.2 (hyb i).2) hS0
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hG (hw i).le]
        have := mul_le_mul_of_nonneg_left hGlow hh0.le
        nlinarith
  obtain ⟨y, hyK, hTy⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hKc hKcv hKne hTc hTK
  have hyb := mem_box_iff.1 hyK.1
  have hy0 : ∀ k, 0 ≤ y k := fun k => (hyb k).1
  have hG : p.eqField y = 0 := by
    have h1 : h • p.eqField y = 0 := by
      have := congrArg (fun v => v - y) hTy
      simpa [hT] using this
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hh0.ne'
    · exact h2
  -- every prevalence is positive, by irreducibility of `β`
  have hall : ∀ i, 0 < y i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, hi₀⟩ := hcon
    have hi₀' : y i₀ = 0 := le_antisymm hi₀ (hy0 i₀)
    have hprop : ∀ l j, y l = 0 → 0 < p.β l j → y j = 0 := by
      intro l j hl hlj
      have h1 := congr_fun hG l
      simp only [eqField, prevalenceRate, hl, mul_zero, neg_zero, sub_zero, one_mul, zero_add,
        Pi.zero_apply] at h1
      have h2 : ∀ m ∈ Finset.univ, 0 ≤ p.β l m * y m * p.zeq y l m := fun m _ =>
        mul_nonneg (mul_nonneg (hβ l m) (hy0 m)) (p.zeq_mem hyb l m).1
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 j (Finset.mem_univ j)
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 hlj.ne'
        · exact h5
      · exact absurd h4 (p.zeq_pos hpos hyb l j).ne'
    have hpow : ∀ n : ℕ, ∀ j, 0 < (p.β ^ n) i₀ j → y j = 0 := by
      intro n
      induction n with
      | zero =>
        intro j hj
        by_cases hij : i₀ = j
        · rw [← hij]; exact hi₀'
        · simp [Matrix.one_apply_ne hij] at hj
      | succ n ih =>
        intro j hj
        rw [pow_succ, Matrix.mul_apply] at hj
        obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
          (by simpa using hj)
        -- `0 < (β^n) i₀ l * β l j` with both factors nonnegative
        have hn : 0 ≤ (p.β ^ n) i₀ l := pow_apply_nonneg hβ n i₀ l
        have h1 : 0 < (p.β ^ n) i₀ l := by
          rcases hn.eq_or_lt with h | h
          · rw [← h, zero_mul] at hl; exact absurd hl (lt_irrefl 0)
          · exact h
        have h2 : 0 < p.β l j := by
          rcases (hβ l j).eq_or_lt with h | h
          · rw [← h, mul_zero] at hl; exact absurd hl (lt_irrefl 0)
          · exact h
        exact hprop l j (ih l h1) h2
    have hzero : ∀ j, y j = 0 := fun j => by
      obtain ⟨n, -, hn⟩ := (isIrreducible_iff_exists_pow_pos hβ).1 p.β_irreducible i₀ j
      exact hpow n j hn
    have := hyK.2
    simp only [mem_ofPred_eq, hzero, mul_zero, Finset.sum_const_zero] at this
    linarith
  refine ⟨y, p.zeq y, ⟨⟨hyb, fun i j => p.zeq_mem hyb i j⟩, fun i => ?_,
    fun i j => p.linkRate_zeq hyb i j⟩, hall⟩
  exact congr_fun hG i

-- If the minimum row sum or the minimum column sum of `F` exceeds `1`, then `R₀ > 1`.
theorem one_lt_R0_of_sum [Nonempty ι]
    (h : (∀ i, 1 < ∑ j, p.nextGenMatrix i j) ∨ (∀ j, 1 < ∑ i, p.nextGenMatrix i j)) :
    1 < p.R0 := by
  rw [p.R0_eq_spectralRadius]
  have hF := p.nextGenMatrix_nonneg
  have hT : spectralRadius ℂ (p.nextGenMatrixᵀ.map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ (p.nextGenMatrix.map (algebraMap ℝ ℂ)) := by
    rw [transpose_map]
    simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_transpose]
  have key : ∃ r : ℝ, 1 < r ∧
      ENNReal.ofReal r ≤ spectralRadius ℂ (p.nextGenMatrix.map (algebraMap ℝ ℂ)) := by
    rcases h with h | h
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ∑ j, p.nextGenMatrix i j
      refine ⟨_, h i₀, le_spectralRadius_of_smul_le_mulVec hF (z := fun _ => 1)
        (fun _ => zero_le_one) (fun h' => one_ne_zero (congrFun h' i₀))
        ((zero_lt_one.trans (h i₀)).le) fun i => ?_⟩
      simpa [mulVec, dotProduct] using hi₀ i
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => ∑ i, p.nextGenMatrix i j
      refine ⟨_, h j₀, ?_⟩
      rw [← hT]
      refine le_spectralRadius_of_smul_le_mulVec (fun i j => hF j i) (z := fun _ => 1)
        (fun _ => zero_le_one) (fun h' => one_ne_zero (congrFun h' j₀))
        ((zero_lt_one.trans (h j₀)).le) fun j => ?_
      simpa [mulVec, dotProduct, transpose_apply] using hj₀ j
  obtain ⟨r, hr, hle⟩ := key
  have hne := spectralRadius_ne_top' (p.nextGenMatrix.map (algebraMap ℝ ℂ))
  calc (1 : ℝ) < r := hr
    _ = (ENNReal.ofReal r).toReal := (ENNReal.toReal_ofReal (zero_lt_one.trans hr).le).symm
    _ ≤ _ := ENNReal.toReal_mono hne hle

omit [DecidableEq ι] in
/-- **Endemic equilibrium of the multigroup adaptive NIMFA model when the row or column sums of
`F` exceed `1`, for continuous awareness and positive link creation.** Let `p` be parameters of
the model (`Params`) with at least one community, and let `F = (β_ij z^DFE_ij / δ_i)_{i,j}`
(`Params.nextGenMatrix`). If every `f^br_ij` and every `f^cr_ij` is continuous on `[0, 1]³`, every
`f^cr_ij` is positive on `[0, 1]³`, and every row sum of `F` exceeds `1` or every column sum of
`F` exceeds `1`, then there is an equilibrium `(y, z)` (`Params.IsEquilibrium`) with every
prevalence `y_i > 0`.

Derived here, not stated in the source: Theorem 5 of M. A. Achterberg, M. Sensi and S. Sottile,
Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states the existence of such an
equilibrium under the sum condition alone, which is false for continuous monotone awareness
functions whose link creation vanishes somewhere (see the test file). -/
theorem exists_endemic_of_sum [Nonempty ι]
    (hcont : ∀ i j, ContinuousOn (p.fbr i j) (Icc 0 1) ∧ ContinuousOn (p.fcr i j) (Icc 0 1))
    (hpos : ∀ i j, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < p.fcr i j x)
    (hsum : (∀ i, 1 < ∑ j, p.nextGenMatrix i j) ∨ (∀ j, 1 < ∑ i, p.nextGenMatrix i j)) :
    ∃ (y : ι → ℝ) (z : ι → ι → ℝ), p.IsEquilibrium y z ∧ ∀ i, 0 < y i := by
  classical
  exact p.exists_endemic_of_one_lt_R0 hcont hpos (p.one_lt_R0_of_sum hsum)

end Params

/-- **Reproduction number and threshold dynamics of the multigroup adaptive NIMFA model**
(Achterberg, Sensi and Sottile 2025, Section 3). Let `ι` be a finite nonempty set of `n`
communities and `p` parameters of the model (`Params`: curing rates `δ_i > 0`; infection rates
`β_ij` forming an irreducible nonnegative matrix; link-breaking and link-creation rates
`ζ_ij, ξ_ij > 0`; awareness functions `f^br_ij`, `f^cr_ij` of `(y_i, y_j, ȳ)`, nonnegative on
`[0, 1]³`, with `ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0`). Let
`z^DFE_ij = ξ_ij f^cr_ij(0) / (ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0))`,
`F = (β_ij z^DFE_ij / δ_i)_{i,j}`, and `R₀ = ρ(M V⁻¹)` with `M_ij = β_ij z^DFE_ij` and
`V = diag(δ_i)`. Then:

1. the equilibria with zero prevalence are exactly the state `(0, z^DFE)`;
2. `R₀ = ρ(F)`, the largest modulus of a complex eigenvalue of `F`;
3. if `δ_i = δ`, `β_ij = β`, `ζ_ij = ζ`, `ξ_ij = ξ`, `f^br_ij = f^br` and `f^cr_ij = f^cr` for all
   `i, j`, then `R₀ = n (β / δ) ξ f^cr(0) / (ζ f^br(0) + ξ f^cr(0))`;
4. if `f^br_ij(0) = 0` for all `i, j`, then every `z^DFE_ij = 1` and `R₀ = ρ((β_ij / δ_i)_{i,j})`,
   the reproduction number of NIMFA on the static network;
5. (after their Theorem 2) if every `f^br_ij` is non-decreasing and every `f^cr_ij`
   non-increasing on `[0, 1]³` for the componentwise order, every `f^br_ij` and every `f^cr_ij` is
   continuous at `0` within `[0, 1]³`, and `R₀ < 1`, then the disease-free equilibrium
   `(0, z^DFE)` is Lyapunov stable (`Params.IsStableDFE`) and every solution tends to it
   (`Params.IsGloballyAttractingDFE`);
6. (after their Corollary 4) if `R₀ > 1` and every `f^br_ij` and every `f^cr_ij` is twice
   continuously differentiable on `[0, 1]³` (`ContDiffOn ℝ 2` on the cube, where the awareness
   functions are used), the disease-free equilibrium is not Lyapunov stable. The proof starts a
   solution at every feasible state: the right-hand side is then Lipschitz on the feasible box and
   points into it on its faces (`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`), so
   `Params.not_isStableDFE` applies.

Solutions (`Params.IsSolution`) are trajectories in the feasible region `[0, 1]^{n + n²}`,
differentiable at every `t > 0` and right-differentiable at `0`, with derivative given by the
model; equilibria (`Params.IsEquilibrium`) are feasible states at which every right-hand side
vanishes.

Source: M. A. Achterberg, M. Sensi and S. Sottile, "A minimal model for multigroup adaptive SIS
epidemics", Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3): Section 2 (the model),
Sections 3.2–3.3 (`z^DFE`, `F`, `R₀ = ρ(F)` in Eqs. (3)–(4), and the two special cases),
Theorem 2 (item 5, which the source states without continuity at `0`) and Corollary 4 (item 6,
whose proof the source defers to van den Driessche and Watmough, who assume twice continuously
differentiable functions). The source's Theorem 5, an
endemic equilibrium when the minimum row or column sum of `F` exceeds `1`, is false as stated (see
the test file); `Params.exists_endemic_of_sum` proves it for continuous awareness functions and
positive link creation, and `Params.exists_escape` gives a uniform escape from the disease-free
equilibrium when `R₀ > 1`; both are derived here, not stated in the source. -/
theorem reproductionNumber_and_equilibria [Nonempty ι] [DecidableEq ι] (p : Params ι) :
    (∀ z : ι → ι → ℝ, p.IsEquilibrium 0 z ↔ z = p.zDFE) ∧
    p.R0 = (spectralRadius ℂ (p.nextGenMatrix.map (algebraMap ℝ ℂ))).toReal ∧
    (∀ (δ₀ β₀ ζ₀ ξ₀ : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), (∀ i, p.δ i = δ₀) → (∀ i j, p.β i j = β₀) →
      (∀ i j, p.ζ i j = ζ₀) → (∀ i j, p.ξ i j = ξ₀) → (∀ i j, p.fbr i j = f) →
      (∀ i j, p.fcr i j = g) →
        p.R0 = Fintype.card ι * (β₀ / δ₀) * (ξ₀ * g 0 / (ζ₀ * f 0 + ξ₀ * g 0))) ∧
    ((∀ i j, p.fbr i j 0 = 0) →
      (∀ i j, p.zDFE i j = 1) ∧
        p.R0 = (spectralRadius ℂ ((of fun i j => p.β i j / p.δ i).map (algebraMap ℝ ℂ))).toReal) ∧
    ((∀ i j, MonotoneOn (p.fbr i j) (Icc 0 1) ∧ AntitoneOn (p.fcr i j) (Icc 0 1)) →
      (∀ i j, ContinuousWithinAt (p.fbr i j) (Icc 0 1) 0 ∧
        ContinuousWithinAt (p.fcr i j) (Icc 0 1) 0) →
      p.R0 < 1 → p.IsStableDFE ∧ p.IsGloballyAttractingDFE) ∧
    (1 < p.R0 →
      (∀ i j, ContDiffOn ℝ 2 (p.fbr i j) (Icc 0 1) ∧ ContDiffOn ℝ 2 (p.fcr i j) (Icc 0 1)) →
        ¬ p.IsStableDFE) :=
  ⟨p.isEquilibrium_zero_iff, p.R0_eq_spectralRadius,
    fun _ _ _ _ _ _ hδ hβ hζ hξ hf hg => p.R0_homogeneous hδ hβ hζ hξ hf hg,
    fun h0 => ⟨p.zDFE_eq_one_of_fbr_zero h0, by
      rw [p.R0_eq_spectralRadius, p.nextGenMatrix_of_fbr_zero h0]⟩,
    fun hmono hcont hR => p.isStableDFE_and_isGloballyAttractingDFE hmono hcont hR,
    fun hR hC => p.not_isStableDFE hR (p.exists_solution_of_contDiffOn hC)⟩

end Domains.Biology.Epidemiology.MultigroupAdaptiveSIS
