/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Patch models with stochastic dispersal: the metapopulation growth rate

A population lives in `n` patches. In the deterministic model the abundances `N i` at the next
time step are `N' i = ∑_j d i j · f j (N j) · N j` (`patchStep`): the fraction `d i j` of the
offspring of patch `j` goes to patch `i`, and `f j` is the per-capita growth function of patch `j`.
In the stochastic model the dispersal matrix and the growth functions depend on a random
environment `ξ t`, i.i.d. in time (`envStep`, `patchTraj`). Linearising at `0` gives the products of
the random matrices `D(ξ t) Λ(0, ξ t)` (`linTraj`) whose growth rate `M` is the *metapopulation
growth rate* (`HasGrowthRate`).

## Main definitions

* `IsPrimitiveMatrix`, `spectralRadiusReal`, `matNorm`: a nonnegative matrix with a positive power,
  the spectral radius of a real matrix and the entrywise `ℓ¹` norm.
* `patchStep`, `IsPatchGrowth`: the deterministic model and the hypotheses of Theorem 2.1 on the
  growth functions; `bhGrowth`, `hassellGrowth`: the Beverton–Holt and Hassell responses.
* `PatchEnv`, `envStep`, `patchTraj`, `linTraj`, `HasGrowthRate`: the random environment
  `(r, κ, d)` of the Beverton–Holt and Hassell models, the random dynamics, its linearisation at
  `0` and the metapopulation growth rate.
* `IsBHEnvironment`, `IsHassellEnvironment`: Assumption 2.3 and Assumption 2.4 on the environment.
* `averageEnv`, `uniformDispersal`: the averaged parameters and the dispersal matrix
  `(1 - η) I + η U_n` with a fraction `η` of the population dispersing uniformly.

## References

* A. Hening and S. Sabharwal, *Population size in stochastic multi-patch ecological models*,
  Journal of Mathematical Biology 92 (2026), 43, <https://doi.org/10.1007/s00285-026-02365-7>;
  open copy arXiv:2511.19743, whose numbering is used: Section 2 (Theorem 2.1, Assumptions 2.1 to
  2.4, Theorems 2.2 to 2.4, the subsection on slow and fast dispersal) and Appendices B and C.
* M. Benaïm and S. J. Schreiber, *Persistence of structured populations in random environments*,
  Theoretical Population Biology 76 (2009), 19–34.
-/

@[expose] public section

namespace Domains.Biology.Ecology.StochasticPatchModel

open MeasureTheory ProbabilityTheory Filter Topology

variable {n : ℕ}

/-- A matrix is **primitive** if it is entrywise nonnegative and some power is entrywise positive.
-/
def IsPrimitiveMatrix (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ D i j) ∧ ∃ k : ℕ, ∀ i j, 0 < (D ^ k) i j

/-- The **spectral radius** of a real matrix, the largest modulus of its complex eigenvalues, as a
real number. -/
noncomputable def spectralRadiusReal (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (M.map ((↑) : ℝ → ℂ))).toReal

/-- The entrywise `ℓ¹` **norm** `∑_{i j} |A i j|` of a matrix (any norm gives an equivalent
condition `E |ln ‖A‖| < ∞`). -/
def matNorm (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- The **deterministic patch model**: `N' i = ∑_j d i j · f j (N j) · N j`, that is
`N' = D Λ(N) N` with `Λ(N) = diag (f j (N j))`.

Source: Hening–Sabharwal (2026), Section 2.1, model (1). -/
def patchStep (D : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ → ℝ) (N : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, D i j * (f j (N j) * N j)

/-- The **hypotheses of Theorem 2.1** on the per-capita growth function `g` of a patch: `g` is
strictly positive, continuous and strictly decreasing on `[0, ∞)`, has a limit `< 1` at `∞`, and
`x ↦ x g x` is strictly increasing on `[0, ∞)` ("decreasing" and "increasing" are read as strict,
as the Beverton–Holt and Hassell responses are).

Source: Hening–Sabharwal (2026), Theorem 2.1. -/
structure IsPatchGrowth (g : ℝ → ℝ) : Prop where
  /-- `g` is strictly positive on `[0, ∞)`. -/
  pos : ∀ x, 0 ≤ x → 0 < g x
  /-- `g` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn g (Set.Ici 0)
  /-- `g` is strictly decreasing on `[0, ∞)`. -/
  strictAnti : StrictAntiOn g (Set.Ici 0)
  /-- The limit of `g` at `∞` is below `1`. -/
  limit_lt_one : ∃ L : ℝ, L < 1 ∧ Tendsto g atTop (𝓝 L)
  /-- `x ↦ x g x` is strictly increasing on `[0, ∞)`. -/
  strictMono_mul : StrictMonoOn (fun x => x * g x) (Set.Ici 0)

/-- The **Beverton–Holt response** `r / (1 + κ x)`.

Source: Hening–Sabharwal (2026), Remark 2.1. -/
noncomputable def bhGrowth (r κ : ℝ) (x : ℝ) : ℝ :=
  r / (1 + κ * x)

/-- The **Hassell response** `α / (1 + K x) ^ c`.

Source: Hening–Sabharwal (2026), Remark 2.1. -/
noncomputable def hassellGrowth (c α K : ℝ) (x : ℝ) : ℝ :=
  α / (1 + K * x) ^ c

/-- The **random environment** of the Beverton–Holt and Hassell models: the growth rates
`r i` (or `α i`), the competition rates `κ i` (or `K i`) and the dispersal matrix `d`. -/
abbrev PatchEnv (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- The **fitness functions** of the Beverton–Holt model in the environment `e = (r, κ, d)`:
`r j / (1 + κ j x)`. -/
noncomputable def bhFitness (e : PatchEnv n) (j : Fin n) (x : ℝ) : ℝ :=
  bhGrowth (e.1 j) (e.2.1 j) x

/-- The **fitness functions** of the Hassell model with the exponent `c` in the environment
`e = (α, K, d)`: `α j / (1 + K j x) ^ c`. -/
noncomputable def hassellFitness (c : ℝ) (e : PatchEnv n) (j : Fin n) (x : ℝ) : ℝ :=
  hassellGrowth c (e.1 j) (e.2.1 j) x

/-- One **random step** `N' = D(e) Λ(N, e) N` of the patch model in the environment `e`, for the
fitness functions `fit` and the dispersal matrix `disp e`.

Source: Hening–Sabharwal (2026), Section 2.2, model (3). -/
def envStep (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (e : PatchEnv n) (N : Fin n → ℝ) : Fin n → ℝ :=
  patchStep (disp e) (fit e) N

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **random dynamics**: `N 0 = N₀` and `N (t + 1) = envStep (ξ t ω) (N t)`.

Source: Hening–Sabharwal (2026), Section 2.2, model (3). -/
def patchTraj (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → PatchEnv n) (N₀ : Fin n → ℝ) (ω : Ω) : ℕ → Fin n → ℝ
  | 0 => N₀
  | t + 1 => envStep fit disp (ξ t ω) (patchTraj fit disp ξ N₀ ω t)

/-- The **linearisation at `0`** of one step, `Ñ' = D(e) Λ(0, e) Ñ`. -/
def linStep (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (e : PatchEnv n) (Ñ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, disp e i j * (fit e j 0 * Ñ j)

/-- The **linearised dynamics** `Ñ (t + 1) = D(ξ t) Λ(0, ξ t) Ñ t`, the product of the random
matrices applied to `Ñ₀`. -/
def linTraj (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → PatchEnv n) (Ñ₀ : Fin n → ℝ) (ω : Ω) : ℕ → Fin n → ℝ
  | 0 => Ñ₀
  | t + 1 => linStep fit disp (ξ t ω) (linTraj fit disp ξ Ñ₀ ω t)

/-- `M` is the **metapopulation growth rate** from the initial vector `Ñ₀` (`M ∈ [-∞, ∞)`):
almost surely `(1 / t) ln (Ñ₁ (t) + ⋯ + Ñ_n (t)) → M` for the linearised dynamics.

Source: Hening–Sabharwal (2026), Section 2.2 (Assumption 2.1 and the sentence after it). -/
def HasGrowthRate (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) (Ñ₀ : Fin n → ℝ) (M : EReal) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ =>
    (((t : ℝ)⁻¹ * Real.log (∑ i, linTraj fit disp ξ Ñ₀ ω t i) : ℝ) : EReal)) atTop (𝓝 M)

/-- The environment is an **i.i.d. sequence** of random variables in `PatchEnv n`. -/
def IsIID (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : Prop :=
  (∀ t, Measurable (ξ t)) ∧ iIndepFun ξ μ ∧ ∀ t, IdentDistrib (ξ t) (ξ 0) μ μ

/-- The **dispersal matrix** of the environment `e = (r, κ, d)`. -/
def dispersal (e : PatchEnv n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of e.2.2

/-- **Assumption 2.3** on the environment of the Beverton–Holt model: `(ξ t)` is i.i.d.,
`E ln⁺ (max_j r_j / κ_j + max_j r_j + 2 max_j r_j κ_j) < ∞`, and almost surely `r i > 0`,
`κ i > 0`, `0 < d i j < 1` and `∑_j d i j = 1`.

Source: Hening–Sabharwal (2026), Assumption 2.3. -/
structure IsBHEnvironment [NeZero n] (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : Prop where
  /-- The environment is i.i.d. -/
  iid : IsIID μ ξ
  /-- The logarithmic moment of the bound on the population. -/
  moment : Integrable (fun ω => max (Real.log
    ((Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j / (ξ 0 ω).2.1 j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j) +
      2 * (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j * (ξ 0 ω).2.1 j))) 0) μ
  /-- Almost surely the parameters are positive and the dispersal matrix has positive entries
  below `1` and row sums `1`. -/
  ae : ∀ᵐ ω ∂μ, (∀ i, 0 < (ξ 0 ω).1 i) ∧ (∀ i, 0 < (ξ 0 ω).2.1 i) ∧
    (∀ i j, 0 < (ξ 0 ω).2.2 i j ∧ (ξ 0 ω).2.2 i j < 1) ∧ ∀ i, ∑ j, (ξ 0 ω).2.2 i j = 1

/-- **Assumption 2.4** on the environment of the Hassell model with the exponent `c`: `c ∈ (0, 1)`,
`(ξ t)` is i.i.d., `E ln⁺ (max_j α_j / K_j ^ c + max_j α_j + max_j α_j K_j ^ 2) < ∞`, and almost
surely `α i > 0`, `K i > 0`, `0 < d i j < 1` and `∑_j d i j = 1`.

Source: Hening–Sabharwal (2026), Assumption 2.4. -/
structure IsHassellEnvironment [NeZero n] (c : ℝ) (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) :
    Prop where
  /-- The exponent is in `(0, 1)`. -/
  exponent : 0 < c ∧ c < 1
  /-- The environment is i.i.d. -/
  iid : IsIID μ ξ
  /-- The logarithmic moment of the bound on the population. -/
  moment : Integrable (fun ω => max (Real.log
    ((Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j / (ξ 0 ω).2.1 j ^ c) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j * (ξ 0 ω).2.1 j ^ 2))) 0) μ
  /-- Almost surely the parameters are positive and the dispersal matrix has positive entries
  below `1` and row sums `1`. -/
  ae : ∀ᵐ ω ∂μ, (∀ i, 0 < (ξ 0 ω).1 i) ∧ (∀ i, 0 < (ξ 0 ω).2.1 i) ∧
    (∀ i j, 0 < (ξ 0 ω).2.2 i j ∧ (ξ 0 ω).2.2 i j < 1) ∧ ∀ i, ∑ j, (ξ 0 ω).2.2 i j = 1

/-- The **averaged environment** `(E r, E κ, E d)` of the environment `ξ`: the means of the
parameters (the Bochner integral, `0` if a parameter is not integrable). -/
noncomputable def averageEnv (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : PatchEnv n :=
  (fun i => ∫ ω, (ξ 0 ω).1 i ∂μ, fun i => ∫ ω, (ξ 0 ω).2.1 i ∂μ,
    fun i j => ∫ ω, (ξ 0 ω).2.2 i j ∂μ)

/-- The **dispersal matrix** `(1 - η) I + η U_n` in which a fraction `η` of the population
disperses and the dispersed individuals are equally likely to go to each of the `n` patches
(`U_n` has all entries `1 / n`).

Source: Hening–Sabharwal (2026), Section 2.4. -/
noncomputable def uniformDispersal (n : ℕ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 - η) * (if i = j then 1 else 0) + η * (n : ℝ)⁻¹

/-- The **Beverton–Holt dispersal** of the environment of the slow and fast dispersal subsection:
the dispersal matrix `uniformDispersal n η`, independent of the environment. -/
noncomputable def uniformDisp (η : ℝ) : PatchEnv n → Matrix (Fin n) (Fin n) ℝ :=
  fun _ => uniformDispersal n η

end Domains.Biology.Ecology.StochasticPatchModel
