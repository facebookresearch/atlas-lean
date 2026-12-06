/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Staged waning immunity with booster vaccination

The susceptible class of an SIRS-type model is split into immunity stages `S_0, …, S_n`, from
maximal immunity (`S_0`, entered at recovery or boosting) to none (`S_n`, entered at birth), with
transmission rates `β_0, …, β_n`. Immunity wanes stage by stage at rate `δ`, infectives recover
at rate `r` into `S_0`, births and deaths occur at the common rate `μ`, and a fraction `p_i` of
stage `S_i` is boosted at rate `ω` back into `S_0` (`p_0 = 0`). With `ω_i = p_i ω` (`boost`) and
`δ_i = (1 - p_i) δ` (`wane`), Elgart's system (2.1) is

* `S_0' = ∑_{i ≥ 1} ω_i S_i - δ S_0 + r I - β_0 I S_0 - μ S_0`,
* `S_i' = -ω_i S_i + δ_{i-1} S_{i-1} - δ_i S_i - β_i I S_i - μ S_i` for `0 < i < n`,
* `S_n' = μ - ω_n S_n + δ_{n-1} S_{n-1} - β_n I S_n - μ S_n`,
* `I' = I (∑_i β_i S_i) - (r + μ) I`.

A state is a function `x : Unit ⊕ Fin (n + 1) → ℝ` with `I = x (.inl ())` and
`S_i = x (.inr i)`. Two booster schemes are compared: scheme A boosts any stages but the last
(`p n = 0`), and scheme B boosts only the least-immune stage (`schemeB`).

## Main definitions

* `Params`, `Admissible`: the parameters, and the conditions `μ > 0`, `r, δ, ω ≥ 0`,
  `0 ≤ p_i ≤ 1`, `β_i ≥ 0` (for `i ≤ n`) and `p_0 = 0`.
* `boost`, `wane`, `outRate`, `suscMatrix`: the rates and the susceptible transfer matrix.
* `field`, `IsSolution`, `IsFeasible`: the vector field, forward solutions and feasible states.
* `stageRatio`, `dfeFirst`, `dfeStage`, `dfe`, `R0`: the explicit disease-free state and the
  reproduction number `R₀ = ∑_i β_i S_{i,D} / (r + μ)`.
* `schemeB`: the parameters of scheme B with booster rate `ω_n = w`.
* `prevalenceEquation`: the scalar equation (3.32) for the endemic prevalence when `δ = 0`.

## Main results

* `field_inr_zero`, `field_inr_of_lt`, `field_inr_last`, `sum_field`: the stage equations of
  system (2.1) for `n ≥ 1` and `p_0 = 0`, and conservation of `∑ S_i + I` for `p_0 = 0`.
* `infectionFree_stable`: for admissible parameters with `n ≥ 1` and `p_n = 0` (for instance
  without vaccination), the state `S_n = 1` is the only infection-free equilibrium, and every
  forward solution with `I(0) = 0` converges to it exponentially, at rates independent of the
  solution (Theorem 3.1).
* `field_dfe`, `eq_dfe_of_field_eq_zero`, `isFeasible_dfe`: for admissible parameters and
  `n ≥ 1`, `dfe` is the unique equilibrium with `I = 0`, and it is feasible (Eqs. (3.5)–(3.6)).
* `ngm_R0_eq`, `dfe_stable`, `dfe_unstable`: for admissible parameters and `n ≥ 1`, `R0` is the
  next-generation number `ρ(F V⁻¹)`; if `R0 < 1` the disease-free state is locally exponentially
  stable, with forward solutions from all nearby states; and if `R0 > 1` it is unstable
  (Theorem 3.2 (a)).
* `dfe_of_p_last_eq_zero`, `R0_of_p_last_eq_zero`: if `μ ≠ 0` and `p_n = 0`, the disease-free
  state is `S_n = 1` and `R0 = β_n / (r + μ)` for every choice of the other coverages
  (Theorem 3.2 (b)).
* `dfeStage_schemeB`, `R0_schemeB`: for `δ ≥ 0`, `μ > 0`, `n ≥ 1` and `w ≥ 0`, the disease-free
  state (3.10) of scheme B and its reproduction number in closed form.
* `strictAntiOn_R0_schemeB`, `R0_schemeB_lt`: for admissible parameters with `n ≥ 1`,
  `β_i ≤ β_n` for `i ≤ n` and `β_0 < β_n`, the reproduction number of scheme B is strictly
  decreasing in `ω_n ≥ 0` and less than `β_n / (r + μ)` for `ω_n > 0` (Theorem 3.2 (c)).
* `R0_schemeB_waning_zero`, `tendsto_R0_schemeB`: for `μ > 0`, `n ≥ 1` and `w ≥ 0` (and
  `r + μ > 0` for the limit), the reproduction number of scheme B at `δ = 0` is
  `(ω_n β_0 + μ β_n) / ((ω_n + μ) (r + μ))`, and it tends to that value as `δ → 0` through
  nonnegative values (Theorem 3.2 (d)).
* `prevalenceEquation_ne_zero`, `existsUnique_prevalenceEquation`: for `μ > 0`, `w ≥ 0` and
  `0 ≤ β_0 ≤ β_n`, the prevalence equation has no root `x ≥ 0` when
  `(w + μ) (μ + r) > β_0 w + β_n μ`, and, when moreover `r ≥ 0`, exactly one root in `[0, 1]`
  when `(w + μ) (μ + r) < β_0 w + β_n μ` (Lemma 3.6 and Remark 3.7).

The perturbative results for slow waning (Theorems 3.4 and 3.9, Lemmas 3.6 and 3.8: existence,
uniqueness, location and stability of the endemic equilibrium for small `δ > 0`) are stated in
`WantedExt.Biology.Epidemiology.StagedWaningImmunityWanted`.

## Implementation notes

* Stage-indexed parameters are functions `ℕ → ℝ`; a model with stages `S_0, …, S_n` reads them
  only at `i ≤ n`. Divisions are real divisions, which give `0` for a zero denominator.
* Local stability uses Lyapunov's indirect method with existence of solutions
  (`MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`), and
  the Hurwitz property of the Jacobian at the disease-free state comes from the next-generation
  theorem (`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one`) for the infected block and from
  the column sums of the Metzler matrix `suscMatrix`
  (`Matrix.isHurwitz_of_sum_col_neg`) for the susceptible block.
* Instability is an escape argument: near the disease-free state the prevalence grows at least
  like `e^{κ t}` for some `κ > 0`, along solutions of a Lipschitz extension of the field.

## References

* S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized
  by the presence of waning immunity*, J. Math. Biol. 87 (2023) 61; preprint arXiv:2109.05605v2
  (2021), Sections 2 and 3 and Appendix A.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Real Filter Set Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.StagedWaningImmunity

/-- **Parameters of the staged-waning-immunity model.** The transmission rate `β i` and the booster
coverage `p i` of the susceptible stage `S_i` (a model with stages `S_0, …, S_n` reads them only for
`i ≤ n`), the waning rate `δ`, the booster vaccination rate `ω`, the recovery rate `r`, and the
common birth and death rate `μ`. The fields are arbitrary real numbers; each result states the
conditions it uses, usually through `Admissible`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1 (the
parameter table and system (2.1)). -/
structure Params where
  /-- transmission rate `β i` of the susceptible stage `S_i` -/
  β : ℕ → ℝ
  /-- booster coverage `p i` of the susceptible stage `S_i` -/
  p : ℕ → ℝ
  /-- waning rate `δ` -/
  δ : ℝ
  /-- booster vaccination rate `ω` -/
  ω : ℝ
  /-- recovery rate `r` -/
  r : ℝ
  /-- birth and death rate `μ` -/
  μ : ℝ

variable (n : ℕ) (P : Params)

/-- **Booster rate of a susceptible stage.** `boost P i = p i * ω`, the rate `ω_i = p_i ω` at which
stage `S_i` is boosted back to the most-immune stage `S_0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, Eq.
(2.2). -/
def boost (i : ℕ) : ℝ := P.p i * P.ω

/-- **Waning rate of a susceptible stage.** `wane P i = (1 - p i) * δ`, the rate `δ_i = (1 - p_i) δ`
at which stage `S_i` passes to stage `S_{i+1}`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, Eq.
(2.2). -/
def wane (i : ℕ) : ℝ := (1 - P.p i) * P.δ

/-- **Disease-free outflow rate of a susceptible stage.** `outRate n P i = boost P i + wane P i + μ`
for `i < n`, and `outRate n P i = boost P i + μ` for `i ≥ n`: the last stage `S_n` does not wane.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eq.
(3.3): `outRate n P i` is `-d_i(0)` when `p_0 = 0`, as `d_0(0) = -(δ + μ)` there. -/
def outRate (i : ℕ) : ℝ := if i < n then boost P i + wane P i + P.μ else boost P i + P.μ

/-- **Susceptible transfer matrix.** The `(n + 1) × (n + 1)` matrix whose entry `(i, j)` is the sum
of `-outRate n P j` if `i = j`, of `boost P j` if `i = 0` and `j ≠ 0`, and of `wane P j` if
`i = j + 1` (each term is `0` when its condition fails, and `i`, `j` are compared as natural
numbers). Its diagonal holds minus the outflow rates, its first row the booster rates of the stages
`j ≥ 1`, and its subdiagonal the waning rates.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the
matrix `A` of Eq. (3.2) (the matrix `M` of Eq. (3.14)). -/
def suscMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    (if (i : ℕ) = j then -outRate n P j else 0) +
      (if (i : ℕ) = 0 ∧ (j : ℕ) ≠ 0 then boost P j else 0) +
      (if (i : ℕ) = (j : ℕ) + 1 then wane P j else 0)

/-- **Vector field of the staged-waning-immunity model.** A state `x : Unit ⊕ Fin (n + 1) → ℝ` holds
the prevalence `I = x (.inl ())` and the susceptible stages `S_i = x (.inr i)` for `i = 0, …, n`.
Write `S = fun j => x (.inr j)`. The `I` component of `field n P x` is
`I * (∑ j, β j * S j - (r + μ))`. Its `S_i` component is
`(suscMatrix n P *ᵥ S) i + c_i + I * (d_i - β i * S i)`, where `c_i = μ` if `i = n` and `0`
otherwise, and `d_i = r` if `i = 0` and `0` otherwise. `field_inr_zero`, `field_inr_of_lt` and
`field_inr_last` write the `S_i` components stage by stage.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, system
(2.1) with the rates of Eq. (2.2). -/
def field (x : Unit ⊕ Fin (n + 1) → ℝ) : Unit ⊕ Fin (n + 1) → ℝ :=
  Sum.elim (fun _ => x (.inl ()) * (∑ j : Fin (n + 1), P.β j * x (.inr j) - (P.r + P.μ)))
    (fun i => (suscMatrix n P *ᵥ fun j => x (.inr j)) i + (if (i : ℕ) = n then P.μ else 0) +
      x (.inl ()) * ((if (i : ℕ) = 0 then P.r else 0) - P.β i * x (.inr i)))

/-- **Admissible parameters.** `Admissible n P` holds when `μ > 0`, `r ≥ 0`, `δ ≥ 0`, `ω ≥ 0`,
`0 ≤ p i ≤ 1` and `β i ≥ 0` for every `i ≤ n`, and `p 0 = 0`, so that the most-immune stage `S_0` is
not boosted.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1
(nonnegative parameters, coverages in `[0, 1]` and `p_0 = 0`; the source also takes `r > 0`,
while `r = 0` is allowed here). -/
structure Admissible : Prop where
  μ_pos : 0 < P.μ
  r_nonneg : 0 ≤ P.r
  δ_nonneg : 0 ≤ P.δ
  ω_nonneg : 0 ≤ P.ω
  p_nonneg : ∀ i ≤ n, 0 ≤ P.p i
  p_le_one : ∀ i ≤ n, P.p i ≤ 1
  p_zero : P.p 0 = 0
  β_nonneg : ∀ i ≤ n, 0 ≤ P.β i

/-- **Disease-free stage ratio.** `stageRatio n P k` is the product, over `j < k`, of
`wane P j / outRate n P (j + 1)` (real division), and `1` for `k = 0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the
product formula (3.5) for `S_{k,D}` with `k < n`. -/
noncomputable def stageRatio (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, wane P j / outRate n P (j + 1)

/-- **Most-immune disease-free stage.** `dfeFirst n P = boost P n / D`, where `D` is the sum of
`outRate n P n * ∑ k ∈ Finset.range n, stageRatio n P k` and
`wane P (n - 1) * stageRatio n P (n - 1)` (real division, so `0` when `D = 0`).

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs.
(3.5)–(3.6), with the constant `c` fixed by the normalization `∑_i S_{i,D} = 1`. -/
noncomputable def dfeFirst : ℝ :=
  boost P n / (outRate n P n * ∑ k ∈ Finset.range n, stageRatio n P k +
    wane P (n - 1) * stageRatio n P (n - 1))

/-- **Disease-free stages.** `dfeStage n P k = stageRatio n P k * dfeFirst n P` for `k < n`, and
otherwise
`dfeStage n P k = (μ + wane P (n - 1) * stageRatio n P (n - 1) * dfeFirst n P) / outRate n P n`
(real division).

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs.
(3.5)–(3.6). -/
noncomputable def dfeStage (k : ℕ) : ℝ :=
  if k < n then stageRatio n P k * dfeFirst n P
  else (P.μ + wane P (n - 1) * stageRatio n P (n - 1) * dfeFirst n P) / outRate n P n

/-- **Disease-free state.** The state with prevalence `0` and susceptible stages `dfeStage n P i`,
`i = 0, …, n`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the
disease-free equilibrium `(S_{i,D})` with `I_D = 0` of Eqs. (3.5)–(3.6). -/
noncomputable def dfe : Unit ⊕ Fin (n + 1) → ℝ := Sum.elim (fun _ => 0) fun i => dfeStage n P i

/-- **Reproduction number of the staged-waning-immunity model.**
`R0 n P = (∑ i, β i * dfeStage n P i) / (r + μ)` (real division), the sum running over the stages
`i = 0, …, n`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (a). -/
noncomputable def R0 : ℝ := (∑ i : Fin (n + 1), P.β i * dfeStage n P i) / (P.r + P.μ)

/-- **Forward solutions of the staged-waning-immunity model.** `IsSolution n P x` says that the
curve `x : ℝ → Unit ⊕ Fin (n + 1) → ℝ` has (two-sided) derivative `field n P (x t)` at every time
`t ≥ 0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, system
(2.1). -/
def IsSolution (x : ℝ → Unit ⊕ Fin (n + 1) → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field n P (x t)) t

/-- **Feasible states.** `IsFeasible n y` says that every component of the state `y` is nonnegative
and that the components add up to `1`, the normalization `∑ S_i + I = 1`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1 (the
normalization condition after system (2.4)). -/
def IsFeasible (y : Unit ⊕ Fin (n + 1) → ℝ) : Prop := (∀ k, 0 ≤ y k) ∧ ∑ k, y k = 1

/-- **Prevalence equation of slow waning.** `prevalenceEquation n P w x` is
`1 + r / (β 0 * x + μ) - β n / (β n * x + μ + w)` minus
`w * β 0 / ((β 0 * x + μ) * (β n * x + μ + w))` (real division), the left side of Eq. (3.32) with
booster rate `ω_n = w`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Lemma 3.6, Eq.
(3.32). -/
noncomputable def prevalenceEquation (w x : ℝ) : ℝ :=
  1 + P.r / (P.β 0 * x + P.μ) - P.β n / (P.β n * x + P.μ + w) -
    w * P.β 0 / ((P.β 0 * x + P.μ) * (P.β n * x + P.μ + w))

variable {n P}

/-! ### The susceptible transfer matrix -/

private theorem boost_nonneg (hP : Admissible n P) {i : ℕ} (hi : i ≤ n) : 0 ≤ boost P i :=
  mul_nonneg (hP.p_nonneg i hi) hP.ω_nonneg

private theorem wane_nonneg (hP : Admissible n P) {i : ℕ} (hi : i ≤ n) : 0 ≤ wane P i :=
  mul_nonneg (by linarith [hP.p_le_one i hi]) hP.δ_nonneg

private theorem outRate_pos (hP : Admissible n P) {i : ℕ} (hi : i ≤ n) : 0 < outRate n P i := by
  have hb := boost_nonneg hP hi
  have hw := wane_nonneg hP hi
  have hμ := hP.μ_pos
  unfold outRate
  split_ifs <;> linarith

private theorem sum_fin_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin (n + 1), f i = ∑ k ∈ Finset.range (n + 1), f k :=
  Fin.sum_univ_eq_sum_range f (n + 1)

/-- **The susceptible transfer matrix is Metzler.** For admissible parameters (`Admissible n P`),
every entry `suscMatrix n P i j` with `i ≠ j` is nonnegative.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2 (the
off-diagonal entries `ω_i` and `δ_i` of the matrix `A` in Eq. (3.2)). -/
theorem suscMatrix_offDiag_nonneg (hP : Admissible n P) (i j : Fin (n + 1)) (hij : i ≠ j) :
    0 ≤ suscMatrix n P i j := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  simp only [suscMatrix, of_apply, hij', ite_false, zero_add]
  have := boost_nonneg hP hj
  have := wane_nonneg hP hj
  split_ifs <;> linarith

/-- **Columns of the susceptible transfer matrix add up to `-μ`.** If `p 0 = 0`, then
`∑ i, suscMatrix n P i j = -μ` for every column `j`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, after
Eq. (3.4) (the left eigenvector `(1, …, 1)` of `A` for the eigenvalue `-μ`). -/
theorem suscMatrix_colSum (hp0 : P.p 0 = 0) (j : Fin (n + 1)) :
    ∑ i, suscMatrix n P i j = -P.μ := by
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  simp only [suscMatrix, of_apply, Finset.sum_add_distrib]
  rw [sum_fin_eq_range (fun k => if k = (j : ℕ) then -outRate n P j else 0),
    sum_fin_eq_range (fun k => if k = 0 ∧ (j : ℕ) ≠ 0 then boost P j else 0),
    sum_fin_eq_range (fun k => if k = (j : ℕ) + 1 then wane P j else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff.2 hj, ite_true]
  have h1 : ∑ k ∈ Finset.range (n + 1), (if k = 0 ∧ (j : ℕ) ≠ 0 then boost P j else 0) =
      if (j : ℕ) ≠ 0 then boost P j else 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0]
    · simp only [hj0, ne_eq, not_false_eq_true, and_true, ite_true]
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 fun _ => boost P j]
      simp
  rw [h1]
  unfold outRate
  by_cases hjn : (j : ℕ) < n
  · have hj1 : (j : ℕ) + 1 < n + 1 := by omega
    simp only [hjn, hj1, ite_true]
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, ne_eq, not_true_eq_false, ite_false, boost, hp0, zero_mul]
      ring
    · simp only [hj0, ne_eq, not_false_eq_true, ite_true]
      ring
  · have hj1 : ¬ ((j : ℕ) + 1 < n + 1) := by omega
    simp only [hjn, hj1, ite_false]
    by_cases hj0 : (j : ℕ) = 0
    · have : (j : ℕ) = 0 := hj0
      simp only [this, ne_eq, not_true_eq_false, ite_false, boost, hp0, zero_mul]
      ring
    · simp only [hj0, ne_eq, not_false_eq_true, ite_true]
      ring

private theorem suscMatrix_mulVec (s : ℕ → ℝ) (i : Fin (n + 1)) :
    (suscMatrix n P *ᵥ fun j => s j) i =
      -outRate n P i * s i +
      (if (i : ℕ) = 0 then
        ∑ k ∈ Finset.range (n + 1), (if k ≠ 0 then boost P k * s k else 0) else 0) +
      (if (i : ℕ) = 0 then 0 else wane P (i - 1) * s (i - 1)) := by
  have hi : (i : ℕ) < n + 1 := i.isLt
  simp only [Matrix.mulVec, dotProduct, suscMatrix, of_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_fin_eq_range (fun k => (if (i : ℕ) = k then -outRate n P k else 0) * s k),
    sum_fin_eq_range (fun k => (if (i : ℕ) = 0 ∧ k ≠ 0 then boost P k else 0) * s k),
    sum_fin_eq_range (fun k => (if (i : ℕ) = k + 1 then wane P k else 0) * s k)]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) (i : ℕ) fun k => -outRate n P k * s k]
  simp only [Finset.mem_range, hi, ite_true]
  congr 1
  · congr 1
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0]
    · simp [hi0]
  · by_cases hi0 : (i : ℕ) = 0
    · simp [hi0]
    · have hcond : ∀ k, ((i : ℕ) = k + 1) ↔ k = (i : ℕ) - 1 := fun k => by omega
      simp only [hcond, hi0, ite_false]
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) ((i : ℕ) - 1) fun k => wane P k * s k]
      have : (i : ℕ) - 1 < n + 1 := by omega
      simp [this]

private theorem sum_suscMatrix_mulVec (hp0 : P.p 0 = 0) (v : Fin (n + 1) → ℝ) :
    ∑ i, (suscMatrix n P *ᵥ v) i = -P.μ * ∑ i, v i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, suscMatrix_colSum hp0, Finset.mul_sum]

private theorem sum_ite_last {M : Type*} [AddCommMonoid M] (c : M) :
    ∑ i : Fin (n + 1), (if (i : ℕ) = n then c else 0) = c := by
  rw [sum_fin_eq_range (fun k => if k = n then c else 0), Finset.sum_ite_eq']
  simp

private theorem sum_ite_first {M : Type*} [AddCommMonoid M] (c : M) :
    ∑ i : Fin (n + 1), (if (i : ℕ) = 0 then c else 0) = c := by
  rw [sum_fin_eq_range (fun k => if k = 0 then c else 0), Finset.sum_ite_eq']
  simp

/-- **Conservation of the total population.** If `p 0 = 0`, then for every state `x` the components
of `field n P x` add up to `μ - μ * ∑ k, x k`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1 (the
sum `∑ S_i + I` is conserved under system (2.1)). -/
theorem sum_field (hp0 : P.p 0 = 0) (x : Unit ⊕ Fin (n + 1) → ℝ) :
    ∑ k, field n P x k = P.μ - P.μ * ∑ k, x k := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [field, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    sum_suscMatrix_mulVec hp0, sum_ite_last, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_ite_first, Fintype.sum_unique]
  ring

/-! ### The disease-free state -/

private theorem stageRatio_zero : stageRatio n P 0 = 1 := by simp [stageRatio]

private theorem stageRatio_succ (k : ℕ) :
    stageRatio n P (k + 1) = stageRatio n P k * (wane P k / outRate n P (k + 1)) := by
  simp only [stageRatio, Finset.prod_range_succ]

private theorem stageRatio_nonneg (hP : Admissible n P) {k : ℕ} (hk : k ≤ n) :
    0 ≤ stageRatio n P k := by
  unfold stageRatio
  refine Finset.prod_nonneg fun j hj => ?_
  have hj' : j < k := Finset.mem_range.1 hj
  exact div_nonneg (wane_nonneg hP (by omega)) (outRate_pos hP (by omega)).le

private theorem dfe_denom_pos (hP : Admissible n P) (hn : 0 < n) :
    0 < outRate n P n * ∑ k ∈ Finset.range n, stageRatio n P k +
      wane P (n - 1) * stageRatio n P (n - 1) := by
  have h1 : 1 ≤ ∑ k ∈ Finset.range n, stageRatio n P k := by
    have := Finset.single_le_sum (f := stageRatio n P) (fun k hk =>
      stageRatio_nonneg hP (Finset.mem_range.1 hk).le) (Finset.mem_range.2 hn)
    rwa [stageRatio_zero] at this
  have h2 := outRate_pos hP (le_refl n)
  have h3 := mul_nonneg (wane_nonneg hP (Nat.sub_le n 1)) (stageRatio_nonneg hP (Nat.sub_le n 1))
  nlinarith

private theorem dfeFirst_nonneg (hP : Admissible n P) (hn : 0 < n) : 0 ≤ dfeFirst n P :=
  div_nonneg (boost_nonneg hP le_rfl) (dfe_denom_pos hP hn).le

private theorem dfeStage_nonneg (hP : Admissible n P) (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    0 ≤ dfeStage n P k := by
  unfold dfeStage
  have h0 := dfeFirst_nonneg hP hn
  split_ifs with hkn
  · exact mul_nonneg (stageRatio_nonneg hP hk) h0
  · refine div_nonneg ?_ (outRate_pos hP le_rfl).le
    have := mul_nonneg (mul_nonneg (wane_nonneg hP (Nat.sub_le n 1))
      (stageRatio_nonneg hP (Nat.sub_le n 1))) h0
    linarith [hP.μ_pos]

private theorem dfeStage_last_pos (hP : Admissible n P) (hn : 0 < n) : 0 < dfeStage n P n := by
  unfold dfeStage
  simp only [lt_irrefl, ite_false]
  refine div_pos ?_ (outRate_pos hP le_rfl)
  have := mul_nonneg (mul_nonneg (wane_nonneg hP (Nat.sub_le n 1))
    (stageRatio_nonneg hP (Nat.sub_le n 1))) (dfeFirst_nonneg hP hn)
  linarith [hP.μ_pos]

private theorem sum_dfeStage (hP : Admissible n P) (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), dfeStage n P k = 1 := by
  rw [Finset.sum_range_succ]
  have hlt : ∀ k ∈ Finset.range n, dfeStage n P k = stageRatio n P k * dfeFirst n P :=
    fun k hk => by simp [dfeStage, Finset.mem_range.1 hk]
  rw [Finset.sum_congr rfl hlt, ← Finset.sum_mul]
  have hD := dfe_denom_pos hP hn
  have hout := outRate_pos hP (le_refl n)
  have houtn : outRate n P n = boost P n + P.μ := by simp [outRate]
  simp only [dfeStage, lt_irrefl, ite_false, dfeFirst]
  rw [houtn] at hD hout ⊢
  set S := ∑ k ∈ Finset.range n, stageRatio n P k
  set w := wane P (n - 1) * stageRatio n P (n - 1)
  have hw : wane P (n - 1) * stageRatio n P (n - 1) * (boost P n / ((boost P n + P.μ) * S + w)) =
      w * (boost P n / ((boost P n + P.μ) * S + w)) := rfl
  rw [hw]
  have hq : boost P n / ((boost P n + P.μ) * S + w) * ((boost P n + P.μ) * S + w) = boost P n :=
    div_mul_cancel₀ _ hD.ne'
  generalize boost P n / ((boost P n + P.μ) * S + w) = q at hq ⊢
  have hne : boost P n + P.μ ≠ 0 := hout.ne'
  rw [show S * q + (P.μ + w * q) / (boost P n + P.μ) =
      (q * ((boost P n + P.μ) * S + w) + P.μ) / (boost P n + P.μ) by field_simp; ring, hq,
    div_self hne]

private theorem sum_dfe (hP : Admissible n P) (hn : 0 < n) : ∑ k, dfe n P k = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [dfe, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
  rw [sum_fin_eq_range (fun k => dfeStage n P k)]
  exact sum_dfeStage hP hn

private theorem field_dfe_inr_of_ne_zero (hP : Admissible n P) (hn : 0 < n) (i : Fin (n + 1))
    (hi : (i : ℕ) ≠ 0) : field n P (dfe n P) (.inr i) = 0 := by
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
  simp only [field, dfe, Sum.elim_inr, Sum.elim_inl, zero_mul, add_zero]
  rw [suscMatrix_mulVec (fun k => dfeStage n P k) i]
  simp only [hi, ite_false, add_zero]
  have hout := (outRate_pos hP hin).ne'
  by_cases hlt : (i : ℕ) < n
  · have hne : (i : ℕ) ≠ n := hlt.ne
    have hsub : (i : ℕ) - 1 < n := by omega
    have hsucc : (i : ℕ) - 1 + 1 = i := by omega
    simp only [hne, ite_false, add_zero, dfeStage, hlt, hsub, ite_true]
    have := stageRatio_succ (n := n) (P := P) ((i : ℕ) - 1)
    rw [hsucc] at this
    rw [this]
    field_simp
    ring
  · have hen : (i : ℕ) = n := by omega
    have hsub : n - 1 < n := by omega
    have hout' : outRate n P n ≠ 0 := (outRate_pos hP le_rfl).ne'
    simp only [hen, ite_true, dfeStage, lt_irrefl, ite_false, hsub]
    field_simp
    ring

/-- **The disease-free state is an equilibrium.** For admissible parameters (`Admissible n P`) and
`n ≥ 1`, `field n P (dfe n P) = 0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs.
(3.2) and (3.5)–(3.6). -/
theorem field_dfe (hP : Admissible n P) (hn : 0 < n) : field n P (dfe n P) = 0 := by
  have hrest : ∀ k, k ≠ .inr 0 → field n P (dfe n P) k = 0 := by
    intro k hk
    cases k with
    | inl u => simp [field, dfe]
    | inr i =>
      have hi : (i : ℕ) ≠ 0 := fun h => hk (by rw [show i = 0 from Fin.ext (by simpa using h)])
      exact field_dfe_inr_of_ne_zero hP hn i hi
  have h0 : field n P (dfe n P) (.inr 0) = 0 := by
    have hs := sum_field hP.p_zero (dfe n P)
    rw [sum_dfe hP hn, mul_one, sub_self, Finset.sum_eq_single (.inr 0) (fun k _ hk => hrest k hk)
      (fun h => absurd (Finset.mem_univ _) h)] at hs
    exact hs
  funext k
  by_cases hk : k = .inr 0
  · rw [hk, h0]; rfl
  · exact hrest k hk

private theorem suscMatrix_mulVec_injective (hP : Admissible n P) :
    Function.Injective (suscMatrix n P).mulVec := by
  have hH : (suscMatrix n P).IsHurwitz :=
    Matrix.isHurwitz_of_sum_col_neg (suscMatrix_offDiag_nonneg hP)
      fun k => by rw [suscMatrix_colSum hP.p_zero]; linarith [hP.μ_pos]
  have hM : (-suscMatrix n P).IsNonsingularMMatrix :=
    ⟨fun i j hij => neg_nonpos.2 (suscMatrix_offDiag_nonneg hP i j hij), by rwa [neg_neg]⟩
  rw [Matrix.mulVec_injective_iff_isUnit, ← IsUnit.neg_iff]
  exact hM.isUnit

/-- **Uniqueness of the disease-free equilibrium.** For admissible parameters (`Admissible n P`) and
`n ≥ 1`, every state `y` with prevalence `y (.inl ()) = 0` and `field n P y = 0` is `dfe n P`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2 (the
matrix `A` of Eq. (3.2) is invertible by Eq. (3.4)) and Theorem 3.2 (a). -/
theorem eq_dfe_of_field_eq_zero (hP : Admissible n P) (hn : 0 < n)
    {y : Unit ⊕ Fin (n + 1) → ℝ} (hy : field n P y = 0) (hI : y (.inl ()) = 0) :
    y = dfe n P := by
  have hS : (suscMatrix n P *ᵥ fun j => y (.inr j)) =
      (suscMatrix n P *ᵥ fun j => dfe n P (.inr j)) := by
    funext i
    have h1 := congrFun hy (.inr i)
    have h2 := congrFun (field_dfe hP hn) (.inr i)
    have hd : dfe n P (.inl ()) = 0 := rfl
    simp only [field, Sum.elim_inr, hI, hd, zero_mul, add_zero, Pi.zero_apply] at h1 h2
    linarith
  have := suscMatrix_mulVec_injective hP hS
  funext k
  cases k with
  | inl u => simpa [dfe] using hI
  | inr i => exact congrFun this i

/-! ### Linearization -/

/-- **Jacobian at an infection-free state.** At every state `E` with prevalence `E (.inl ()) = 0`,
the vector field `field n P` has Fréchet derivative the block matrix
`fromBlocks (F - V) 0 C (suscMatrix n P)` (rows and columns ordered as `Unit ⊕ Fin (n + 1)`), where
`F` and `V` are the `1 × 1` matrices `(∑ j, β j * E (.inr j))` and `(r + μ)`, and the column `C` has
entry `c_i - β i * E (.inr i)` at stage `i`, with `c_i = r` if `i = 0` and `0` otherwise. This is
the block lower-triangular form of van den Driessche and Watmough, with `I` the only infected
compartment.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, the
Jacobian (3.12) at the disease-free equilibrium; P. van den Driessche and J. Watmough,
*Reproduction numbers and sub-threshold endemic equilibria for compartmental models of disease
transmission*, Math. Biosci. 180 (2002) 29–48, Lemma 1. -/
theorem hasFDerivAt_field_of_infected_eq_zero {E : Unit ⊕ Fin (n + 1) → ℝ}
    (hE : E (.inl ()) = 0) :
    HasFDerivAt (field n P) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (fromBlocks ((∑ j : Fin (n + 1), P.β j * E (.inr j)) • (1 : Matrix Unit Unit ℝ) -
          (P.r + P.μ) • 1) 0
        (Matrix.of fun (i : Fin (n + 1)) (_ : Unit) =>
          (if (i : ℕ) = 0 then P.r else 0) - P.β i * E (.inr i))
        (suscMatrix n P)))) E := by
  have hP : ∀ k : Unit ⊕ Fin (n + 1), HasFDerivAt (fun z : Unit ⊕ Fin (n + 1) → ℝ => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ⊕ Fin (n + 1) => ℝ) k) E :=
    fun k => hasFDerivAt_apply k E
  rw [hasFDerivAt_pi']
  intro k
  cases k with
  | inl u =>
    have h := (hP (Sum.inl ())).mul ((HasFDerivAt.sum (u := Finset.univ)
      fun j _ => (hP (Sum.inr j)).const_mul (P.β j)).sub_const (P.r + P.μ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hE]
    · simp [field]
  | inr i =>
    have h1 := HasFDerivAt.sum (u := Finset.univ)
      fun j _ => (hP (Sum.inr j)).const_mul (suscMatrix n P i j)
    have h2 := (hP (Sum.inl ())).mul ((hasFDerivAt_const
      (if (i : ℕ) = 0 then P.r else 0) E).sub ((hP (Sum.inr i)).const_mul (P.β i)))
    have h := (h1.add_const (if (i : ℕ) = n then P.μ else 0)).add h2
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hE]
      ring
    · simp [field, Matrix.mulVec, dotProduct]

/-- **The vector field is `C¹`.** `field n P` is continuously differentiable on
`Unit ⊕ Fin (n + 1) → ℝ`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1 (the
right-hand side of system (2.1) is polynomial). -/
theorem contDiff_field : ContDiff ℝ 1 (field n P) := by
  rw [contDiff_pi]
  intro k
  cases k with
  | inl u =>
    simp only [field, Sum.elim_inl]
    fun_prop
  | inr i =>
    simp only [field, Sum.elim_inr, Matrix.mulVec, dotProduct]
    fun_prop

/-! ### Reproduction number and threshold -/

/-- **The disease-free state is feasible.** For admissible parameters (`Admissible n P`) and
`n ≥ 1`, the components of `dfe n P` are nonnegative and add up to `1`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2 (the
normalization after Eq. (3.4) and the nonnegativity of `c` after Eq. (3.5)). -/
theorem isFeasible_dfe (hP : Admissible n P) (hn : 0 < n) : IsFeasible n (dfe n P) := by
  refine ⟨fun k => ?_, sum_dfe hP hn⟩
  rcases k with u | i
  · exact le_rfl
  · exact dfeStage_nonneg hP hn (Nat.lt_succ_iff.1 i.isLt)

private theorem dfe_infected : dfe n P (.inl ()) = 0 := rfl

private theorem dfe_stage (i : Fin (n + 1)) : dfe n P (.inr i) = dfeStage n P i := rfl

private theorem sum_beta_dfe_nonneg (hP : Admissible n P) (hn : 0 < n) :
    0 ≤ ∑ j : Fin (n + 1), P.β j * dfe n P (.inr j) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.β_nonneg j (Nat.lt_succ_iff.1 j.isLt))
    (dfeStage_nonneg hP hn (Nat.lt_succ_iff.1 j.isLt))

/-- **The reproduction number is the next-generation number.** For admissible parameters
(`Admissible n P`) and `n ≥ 1`, the spectral radius `ρ(F V⁻¹)` of the `1 × 1` next-generation matrix
with `F = (∑ j, β j * S_{j,D})` and `V = (r + μ)` (`NextGenerationMatrix.R0`) equals `R0 n P`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2 (the
next-generation matrix `(r + μ)⁻¹ ∑ β_i S_{i,D}` after Eq. (3.14)); P. van den Driessche and J.
Watmough, *Reproduction numbers and sub-threshold endemic equilibria for compartmental models of
disease transmission*, Math. Biosci. 180 (2002) 29–48, Theorem 2. -/
theorem ngm_R0_eq (hP : Admissible n P) (hn : 0 < n) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      ((∑ j : Fin (n + 1), P.β j * dfe n P (.inr j)) • (1 : Matrix Unit Unit ℝ))
      ((P.r + P.μ) • 1) = R0 n P := by
  rw [MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg
    (sum_beta_dfe_nonneg hP hn) (by linarith [hP.μ_pos, hP.r_nonneg])]
  rfl

/-- **The susceptible transfer matrix is Hurwitz.** For admissible parameters (`Admissible n P`),
every complex eigenvalue of `suscMatrix n P` has negative real part.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2 (the
Geršgorin argument after Eq. (3.14): the eigenvalues have real part at most `-μ`). -/
theorem isHurwitz_suscMatrix (hP : Admissible n P) : (suscMatrix n P).IsHurwitz :=
  Matrix.isHurwitz_of_sum_col_neg (suscMatrix_offDiag_nonneg hP)
    fun k => by rw [suscMatrix_colSum hP.p_zero]; linarith [hP.μ_pos]

/-- **Local exponential stability of the disease-free state.** For admissible parameters
(`Admissible n P`), `n ≥ 1` and `R0 n P < 1`, there are `δ, C, α > 0` such that every state `x₀`
with `‖x₀ - dfe n P‖ < δ` (sup norm) is the initial state of a forward solution (`IsSolution n P`),
and every forward solution `x` with `x 0 = x₀` satisfies
`‖x t - dfe n P‖ ≤ C e^{-α t} ‖x₀ - dfe n P‖` for all `t ≥ 0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (a)
(asymptotic stability when `∑ β_i S_{i,D} < r + μ`). -/
theorem dfe_stable (hP : Admissible n P) (hn : 0 < n) (hR : R0 n P < 1) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ : Unit ⊕ Fin (n + 1) → ℝ,
      ‖x₀ - dfe n P‖ < δ → (∃ x, x 0 = x₀ ∧ IsSolution n P x) ∧
        ∀ x, IsSolution n P x → x 0 = x₀ → ∀ t, 0 ≤ t →
          ‖x t - dfe n P‖ ≤ C * exp (-(α * t)) * ‖x₀ - dfe n P‖ := by
  have hrμ : 0 < P.r + P.μ := by linarith [hP.μ_pos, hP.r_nonneg]
  have hJ := hasFDerivAt_field_of_infected_eq_zero (n := n) (P := P) (E := dfe n P)
    (dfe_infected (n := n) (P := P))
  refine MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
    (field_dfe hP hn) hJ ?_ contDiff_field.contDiffAt
  exact MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff.2
    ⟨(MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one
      (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.smul_one_nonneg
        (sum_beta_dfe_nonneg hP hn))
      (Matrix.isNonsingularMMatrix_smul_one hrμ)).2 (by rw [ngm_R0_eq hP hn]; exact hR),
      isHurwitz_suscMatrix hP⟩

private theorem lt_sum_of_one_lt_R0 (hP : Admissible n P) (hR : 1 < R0 n P) :
    P.r + P.μ < ∑ j : Fin (n + 1), P.β j * dfe n P (.inr j) := by
  have hrμ : 0 < P.r + P.μ := by linarith [hP.μ_pos, hP.r_nonneg]
  unfold R0 at hR
  rwa [one_lt_div hrμ] at hR

private theorem isFeasible_perturb (hP : Admissible n P) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (haS : a ≤ dfeStage n P n) :
    IsFeasible n (dfe n P + a • (Pi.single (.inl ()) 1 - Pi.single (.inr (Fin.last n)) 1)) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases k with u | i
    · simp [dfe, ha]
    · have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.isLt
      by_cases hi : i = Fin.last n
      · subst hi
        simp [dfe]
        linarith
      · simp [dfe, hi, dfeStage_nonneg hP hn hin]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true,
      sub_self, mul_zero, add_zero]
    exact sum_dfe hP hn

/-- **Instability of the disease-free state.** For admissible parameters (`Admissible n P`), `n ≥ 1`
and `R0 n P > 1`, there is `ε > 0` such that for every `η > 0` there are a curve `x` and a time
`T ≥ 0` with `x 0` feasible (`IsFeasible n`) and `‖x 0 - dfe n P‖ < η`, with derivative
`field n P (x t)` at every `t ∈ [0, T]`, and with `‖x T - dfe n P‖ ≥ ε` (sup norm).

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (a)
(instability when `∑ β_i S_{i,D} > r + μ`). -/
theorem dfe_unstable (hP : Admissible n P) (hn : 0 < n) (hR : 1 < R0 n P) :
    ∃ ε > 0, ∀ η > 0, ∃ x : ℝ → Unit ⊕ Fin (n + 1) → ℝ, ∃ T, 0 ≤ T ∧
      IsFeasible n (x 0) ∧ ‖x 0 - dfe n P‖ < η ∧
      (∀ t ∈ Icc 0 T, HasDerivAt x (field n P (x t)) t) ∧ ε ≤ ‖x T - dfe n P‖ := by
  set E := dfe n P with hEdef
  have hE0 : E (.inl ()) = 0 := rfl
  set h : (Unit ⊕ Fin (n + 1) → ℝ) → ℝ :=
    fun z => ∑ j : Fin (n + 1), P.β j * z (.inr j) - (P.r + P.μ) with hh
  have hhc : Continuous h := by
    simp only [hh]
    fun_prop
  have hhE : 0 < h E := by
    have := lt_sum_of_one_lt_R0 hP hR
    simp only [hh]
    linarith
  set κ := h E / 2 with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨ρ₂, hρ₂, hball₂⟩ : ∃ ρ₂ > 0, ∀ z, dist z E < ρ₂ → κ < h z := by
    have := (hhc.continuousAt (x := E)).eventually (lt_mem_nhds (show κ < h E by linarith))
    exact Metric.eventually_nhds_iff.1 this
  obtain ⟨ρ, hρ, K, g, hgLip, hgEq⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_lipschitzWith_eqOn_closedBall
      (contDiff_field (n := n) (P := P)).contDiffAt (xstar := E)
  set ε := min ρ ρ₂ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hερ : ε ≤ ρ := by
    have := min_le_left ρ ρ₂
    linarith
  have hερ₂ : ε < ρ₂ := by
    have := min_le_right ρ ρ₂
    linarith
  refine ⟨ε, hε, fun η hη => ?_⟩
  have hSn := dfeStage_last_pos hP hn
  set a := min (min (η / 2) (ε / 2)) (dfeStage n P n) with hadef
  have ha : 0 < a := lt_min (lt_min (by linarith) (by linarith)) hSn
  have haη : a < η := by
    have : a ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have haε : a < ε := by
    have : a ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have haS : a ≤ dfeStage n P n := min_le_right _ _
  set v : Unit ⊕ Fin (n + 1) → ℝ := Pi.single (.inl ()) 1 - Pi.single (.inr (Fin.last n)) 1
  set x₀ : Unit ⊕ Fin (n + 1) → ℝ := E + a • v
  have hx₀norm : ‖x₀ - E‖ ≤ a := by
    rw [show x₀ - E = a • v by simp [x₀]]
    refine (pi_norm_le_iff_of_nonneg ha.le).2 fun k => ?_
    rcases k with u | i
    · simp [v, abs_of_pos ha]
    · by_cases hi : i = Fin.last n
      · simp [v, hi, abs_of_pos ha]
      · simp [v, hi, ha.le]
  obtain ⟨y, hy, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ K (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy.2 t).continuousAt
  have hsolve : ∀ t, ‖y t - E‖ ≤ ρ → HasDerivAt y (field n P (y t)) t := fun t ht => by
    have hin : y t ∈ Metric.closedBall E ρ := by rwa [Metric.mem_closedBall, dist_eq_norm]
    have := hy.2 t
    rwa [← hgEq hin] at this
  have hesc : ∃ T₁, 0 ≤ T₁ ∧ ε ≤ ‖y T₁ - E‖ := by
    by_contra hcon
    push Not at hcon
    set d : ℝ → ℝ := fun t => y t (.inl ()) with hddef
    have hd : ∀ t, 0 ≤ t → HasDerivAt d (d t * h (y t)) t := fun t ht => by
      have := hasDerivAt_pi.1 (hsolve t ((hcon t ht).le.trans hερ)) (.inl ())
      simpa [field, hddef, hh] using this
    have hhy : ∀ t, 0 ≤ t → κ < h (y t) := fun t ht =>
      hball₂ _ (by rw [dist_eq_norm]; exact (hcon t ht).trans hερ₂)
    set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h (y s) with hHdef
    have hHd : ∀ t, HasDerivAt H (h (y t)) t := fun t =>
      ((hhc.comp hyc).integral_hasStrictDerivAt 0 t).hasDerivAt
    set φ : ℝ → ℝ := fun t => d t * exp (-H t) with hφdef
    have hφ : ∀ t, 0 ≤ t → HasDerivAt φ 0 t := fun t ht => by
      have := (hd t ht).mul ((hHd t).neg.exp)
      convert this using 1
      ring
    have hφc : ∀ t, 0 ≤ t → φ t = φ 0 := fun t ht =>
      constant_of_has_deriv_right_zero (f := φ) (a := 0) (b := t)
        (fun s hs => (hφ s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hφ s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    have hd0 : d 0 = a := by
      simp [hddef, hy.1, x₀, v, hE0]
    have hH0 : H 0 = 0 := by simp [hHdef]
    have hHge : ∀ t, 0 ≤ t → κ * t ≤ H t := fun t ht => by
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => κ)
        (g := fun s => h (y s)) ht intervalIntegrable_const
        ((hhc.comp hyc).intervalIntegrable 0 t) (fun s hs => (hhy s hs.1).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
      change κ * t ≤ ∫ s in (0 : ℝ)..t, h (y s)
      linarith
    have hdge : ∀ t, 0 ≤ t → a * exp (κ * t) ≤ d t := fun t ht => by
      have h1 := hφc t ht
      simp only [hφdef, hd0, hH0, neg_zero, exp_zero, mul_one] at h1
      have h2 : d t = a * exp (H t) := by
        rw [← h1, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      rw [h2]
      gcongr
      exact hHge t ht
    have hdlt : ∀ t, 0 ≤ t → d t < ε := fun t ht => by
      have h1 := norm_le_pi_norm (y t - E) (.inl ())
      have h2 : |d t| ≤ ‖y t - E‖ := by simpa [hddef, hE0, Real.norm_eq_abs] using h1
      exact (le_abs_self _).trans_lt (h2.trans_lt (hcon t ht))
    have ht₀ : 0 ≤ ε / (a * κ) := by positivity
    have h1 := hdge _ ht₀
    have h2 := hdlt _ ht₀
    have h3 := add_one_le_exp (κ * (ε / (a * κ)))
    have h4 : κ * (ε / (a * κ)) = ε / a := by field_simp
    rw [h4] at h3
    have h5 : a * (ε / a + 1) = ε + a := by field_simp
    have h6 : a * (ε / a + 1) ≤ a * exp (ε / a) := mul_le_mul_of_nonneg_left h3 ha.le
    rw [h4] at h1
    linarith
  obtain ⟨T₁, hT₁, hT₁ε⟩ := hesc
  set S : Set ℝ := {t | 0 ≤ t ∧ ε ≤ ‖y t - E‖} with hSdef
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const ((hyc.sub continuous_const).norm))
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hTmem : sInf S ∈ S := hSc.csInf_mem ⟨T₁, hT₁, hT₁ε⟩ hSb
  have hbefore : ∀ t, 0 ≤ t → t < sInf S → ‖y t - E‖ < ε := fun t ht htT => by
    by_contra hc
    push Not at hc
    exact absurd (csInf_le hSb ⟨ht, hc⟩) (not_le.2 htT)
  have hx₀lt : ‖x₀ - E‖ < ε := hx₀norm.trans_lt haε
  have hTpos : 0 < sInf S := by
    rcases hTmem.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have := hTmem.2
      rw [← h', hy.1] at this
      linarith
  have hTle : ‖y (sInf S) - E‖ ≤ ε := by
    have hcl : sInf S ∈ closure (Ico 0 (sInf S)) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hTpos.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl
      ((hyc.sub continuous_const).norm.continuousWithinAt) continuousWithinAt_const
      fun t ht => (hbefore t ht.1 ht.2).le
  refine ⟨y, sInf S, hTpos.le, ?_, ?_, fun t ht => hsolve t ?_, hTmem.2⟩
  · rw [hy.1]
    exact isFeasible_perturb hP hn ha.le haS
  · rw [hy.1]
    exact hx₀norm.trans_lt haη
  · rcases ht.2.lt_or_eq with h' | h'
    · exact (hbefore t ht.1 h').le.trans hερ
    · rw [h']
      exact hTle.trans hερ

/-! ### Boosting stages other than the last (scheme A) and infection-free dynamics -/

private theorem dfeStage_of_p_last_eq_zero (hμ : P.μ ≠ 0) (hpn : P.p n = 0) (k : ℕ) :
    dfeStage n P k = if k < n then 0 else 1 := by
  have hb : boost P n = 0 := by simp [boost, hpn]
  have hout : outRate n P n = P.μ := by simp [outRate, hb]
  have h0 : dfeFirst n P = 0 := by simp [dfeFirst, hb]
  unfold dfeStage
  split_ifs <;> simp [h0, hout, hμ]

/-- **Disease-free state without boosting of the last stage.** If `μ ≠ 0` and `p n = 0`, then
`dfe n P` has `S_n = 1` and all other components `0`, whatever the coverages `p i` of the other
stages.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eq.
(3.9), and Theorem 3.2 (b). -/
theorem dfe_of_p_last_eq_zero (hμ : P.μ ≠ 0) (hpn : P.p n = 0) :
    dfe n P = Sum.elim (fun _ => (0 : ℝ)) (Pi.single (Fin.last n) 1) := by
  funext k
  cases k with
  | inl u => rfl
  | inr i =>
    simp only [dfe, Sum.elim_inr, dfeStage_of_p_last_eq_zero hμ hpn]
    by_cases hi : i = Fin.last n
    · subst hi
      simp
    · have : (i : ℕ) < n := Fin.val_lt_last hi
      simp [hi, this]

/-- **Boosting stages other than the last leaves the reproduction number unchanged.** If `μ ≠ 0` and
`p n = 0`, then `R0 n P = β n / (r + μ)`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (b). -/
theorem R0_of_p_last_eq_zero (hμ : P.μ ≠ 0) (hpn : P.p n = 0) :
    R0 n P = P.β n / (P.r + P.μ) := by
  unfold R0
  rw [sum_fin_eq_range (fun k => P.β k * dfeStage n P k), Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk => by
      simp [dfeStage_of_p_last_eq_zero hμ hpn, Finset.mem_range.1 hk]]
  simp [dfeStage_of_p_last_eq_zero hμ hpn]

private theorem suscMatrix_mulVec_last (hn : 0 < n) (hpn : P.p n = 0) :
    suscMatrix n P *ᵥ Pi.single (Fin.last n) 1 = -P.μ • Pi.single (Fin.last n) 1 := by
  have hs : (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) =
      fun j : Fin (n + 1) => if (j : ℕ) = n then (1 : ℝ) else 0 := by
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp
    · have : (j : ℕ) ≠ n := fun h => hj (Fin.ext (by simpa using h))
      simp [hj, this]
  have hb : boost P n = 0 := by simp [boost, hpn]
  have hout : outRate n P n = P.μ := by simp [outRate, hb]
  have hsum : ∑ k ∈ Finset.range (n + 1), (if k ≠ 0 then boost P k *
      (if k = n then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = n
    · simp [hk, hb]
    · simp [hk]
  funext i
  rw [hs, suscMatrix_mulVec (fun k => if k = n then (1 : ℝ) else 0) i, hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) = n
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n - 1 ≠ n := by omega
    simp [hi, hout, hn0, hn1]
  · by_cases hi0 : (i : ℕ) = 0
    · have h0n : (0 : ℕ) ≠ n := by omega
      simp [hi0, h0n]
    · have h1 : (i : ℕ) - 1 ≠ n := by omega
      simp [hi, hi0, h1]

private theorem hasDerivAt_infected {x : ℝ → Unit ⊕ Fin (n + 1) → ℝ} {t : ℝ}
    (hx : HasDerivAt x (field n P (x t)) t) :
    HasDerivAt (fun s => x s (.inl ()))
      (x t (.inl ()) * (∑ j : Fin (n + 1), P.β j * x t (.inr j) - (P.r + P.μ))) t := by
  simpa [field] using hasDerivAt_pi.1 hx (.inl ())

private theorem infected_eq_zero {x : ℝ → Unit ⊕ Fin (n + 1) → ℝ} (hx : IsSolution n P x)
    (h0 : x 0 (.inl ()) = 0) (T : ℝ) (hT : 0 ≤ T) : x T (.inl ()) = 0 := by
  set h : (Unit ⊕ Fin (n + 1) → ℝ) → ℝ :=
    fun z => ∑ j : Fin (n + 1), P.β j * z (.inr j) - (P.r + P.μ) with hh
  have hhc : Continuous h := by
    simp only [hh]
    fun_prop
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx t ht.1).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hhc.comp_continuousOn hcont)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => x s (.inl ()))
    (f' := fun s => x s (.inl ()) * h (x s)) (K := K) (a := 0) (b := T)
    (fun t ht => ((continuous_apply _).continuousAt.comp
      (hx t ht.1).continuousAt).continuousWithinAt)
    (fun t ht => (hasDerivAt_infected (hx t ht.1)).hasDerivWithinAt) h0
    (fun t ht => by
      rw [norm_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _))
    T ⟨hT, le_rfl⟩
  exact this

/-- **Infection-free dynamics.** Let the parameters be admissible (`Admissible n P`), with `n ≥ 1`
and `p n = 0`; this includes the model without vaccination, `p = 0`. Write
`e_n = Pi.single (Fin.last n) 1` for the state of the stages with `S_n = 1` and `S_i = 0` for
`i < n`.

1. The only state with prevalence `0` at which `field n P` vanishes has stages `e_n`.
2. There are `C, α > 0` such that every forward solution `x` (`IsSolution n P x`) with
   `x 0 (.inl ()) = 0` keeps `x t (.inl ()) = 0` and satisfies
   `‖S(t) - e_n‖ ≤ C e^{-α t} ‖S(0) - e_n‖` for all `t ≥ 0`, where `S(t) = fun i => x t (.inr i)`
   (sup norm).

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.1 (with
system (3.1)) and its proof in Appendix A. -/
theorem infectionFree_stable (hP : Admissible n P) (hn : 0 < n) (hpn : P.p n = 0) :
    (∀ y : Unit ⊕ Fin (n + 1) → ℝ, field n P y = 0 → y (.inl ()) = 0 →
      y = Sum.elim (fun _ => (0 : ℝ)) (Pi.single (Fin.last n) 1)) ∧
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Unit ⊕ Fin (n + 1) → ℝ, IsSolution n P x →
      x 0 (.inl ()) = 0 → ∀ t, 0 ≤ t → x t (.inl ()) = 0 ∧
        ‖(fun i => x t (.inr i)) - Pi.single (Fin.last n) 1‖ ≤
          C * exp (-(α * t)) * ‖(fun i => x 0 (.inr i)) - Pi.single (Fin.last n) 1‖ := by
  have hμ : P.μ ≠ 0 := hP.μ_pos.ne'
  refine ⟨fun y hy hI => (eq_dfe_of_field_eq_zero hP hn hy hI).trans
    (dfe_of_p_last_eq_zero hμ hpn), ?_⟩
  obtain ⟨C, α, hC, hα, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.linear_globalSolution_decay
      (isHurwitz_suscMatrix hP)
  refine ⟨C, α, hC, hα, fun x hx h0 t ht => ⟨infected_eq_zero hx h0 t ht, ?_⟩⟩
  set e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1 with hedef
  have hy : ∀ s, 0 ≤ s → HasDerivAt (fun u => (fun i => x u (.inr i)) - e)
      (suscMatrix n P *ᵥ ((fun i => x s (.inr i)) - e)) s := fun s hs => by
    have hI := infected_eq_zero hx h0 s hs
    have hS : HasDerivAt (fun u => fun i => x u (.inr i))
        (suscMatrix n P *ᵥ (fun i => x s (.inr i)) + P.μ • e) s := by
      refine hasDerivAt_pi.2 fun i => ?_
      have := hasDerivAt_pi.1 (hx s hs) (.inr i)
      convert this using 1
      by_cases hi : i = Fin.last n
      · subst hi
        simp [field, hI, hedef]
      · have : (i : ℕ) ≠ n := fun h => hi (Fin.ext (by simpa using h))
        simp [field, hI, hedef, hi, this]
    have := hS.sub_const e
    convert this using 1
    rw [Matrix.mulVec_sub, suscMatrix_mulVec_last hn hpn]
    simp only [neg_smul, sub_neg_eq_add]
    rfl
  have := hdec _ hy t ht
  simpa using this

/-! ### Boosting only the least-immune stage (scheme B) -/

variable (n) in
/-- **Boosting only the least-immune stage.** `schemeB n P w` is `P` with coverages `p n = 1` and
`p i = 0` for `i ≠ n`, and with booster vaccination rate `ω = w`, so that only the last stage `S_n`
is boosted, at rate `p n * ω = w`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, system
(2.4) with `ω_n = w`. -/
def schemeB (P : Params) (w : ℝ) : Params :=
  { P with p := fun i => if i = n then 1 else 0, ω := w }

@[simp] private theorem schemeB_μ (w : ℝ) : (schemeB n P w).μ = P.μ := rfl
@[simp] private theorem schemeB_δ (w : ℝ) : (schemeB n P w).δ = P.δ := rfl
@[simp] private theorem schemeB_r (w : ℝ) : (schemeB n P w).r = P.r := rfl
@[simp] private theorem schemeB_β (w : ℝ) : (schemeB n P w).β = P.β := rfl

private theorem schemeB_boost (w : ℝ) (i : ℕ) :
    boost (schemeB n P w) i = if i = n then w else 0 := by
  by_cases hi : i = n <;> simp [boost, schemeB, hi]

private theorem schemeB_wane (w : ℝ) (i : ℕ) :
    wane (schemeB n P w) i = if i = n then 0 else P.δ := by
  by_cases hi : i = n <;> simp [wane, schemeB, hi]

private theorem schemeB_stageRatio (w : ℝ) {k : ℕ} (hk : k < n) :
    stageRatio n (schemeB n P w) k = (P.δ / (P.δ + P.μ)) ^ k := by
  induction k with
  | zero => exact stageRatio_zero
  | succ k ih =>
    rw [stageRatio_succ, ih (by omega), pow_succ]
    have h1 : k ≠ n := by omega
    have h2 : k + 1 ≠ n := by omega
    have h3 : k + 1 < n := hk
    simp [schemeB_wane, h1, outRate, h3, schemeB_boost, h2]

private theorem schemeB_admissible (hP : Admissible n P) (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w) :
    Admissible n (schemeB n P w) where
  μ_pos := hP.μ_pos
  r_nonneg := hP.r_nonneg
  δ_nonneg := hP.δ_nonneg
  ω_nonneg := hw
  p_nonneg i _ := by by_cases hi : i = n <;> simp [schemeB, hi]
  p_le_one i _ := by by_cases hi : i = n <;> simp [schemeB, hi]
  p_zero := by simp [schemeB, hn.ne]
  β_nonneg := hP.β_nonneg

/-- **Disease-free state when only the least-immune stage is boosted.** If `δ ≥ 0`, `μ > 0`,
`n ≥ 1`, `w ≥ 0` and `k ≤ n`, write `σ = δ / (δ + μ)` and `ν = 1 - σ^n * (w / (w + μ))`. Then
`dfeStage n (schemeB n P w) k` is `ν⁻¹ * (μ / (δ + μ)) * (w / (w + μ)) * σ^k` for `k < n`, and
`ν⁻¹ * (μ / (w + μ))` for `k = n`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eq.
(3.10). -/
theorem dfeStage_schemeB (hδ : 0 ≤ P.δ) (hμ : 0 < P.μ) (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w)
    {k : ℕ} (hk : k ≤ n) :
    dfeStage n (schemeB n P w) k =
      if k < n then
        (1 - (P.δ / (P.δ + P.μ)) ^ n * (w / (w + P.μ)))⁻¹ * (P.μ / (P.δ + P.μ)) *
          (w / (w + P.μ)) * (P.δ / (P.δ + P.μ)) ^ k
      else (1 - (P.δ / (P.δ + P.μ)) ^ n * (w / (w + P.μ)))⁻¹ * (P.μ / (w + P.μ)) := by
  set σ := P.δ / (P.δ + P.μ) with hσ
  have hdμ : 0 < P.δ + P.μ := by linarith
  have hwμ : 0 < w + P.μ := by linarith
  have hσ0 : 0 ≤ σ := div_nonneg hδ hdμ.le
  have hσ1 : σ < 1 := (div_lt_one hdμ).2 (by linarith)
  have hσn : σ ^ n < 1 := pow_lt_one₀ hσ0 hσ1 hn.ne'
  have hwq : w / (w + P.μ) < 1 := (div_lt_one hwμ).2 (by linarith)
  have hν : 0 < 1 - σ ^ n * (w / (w + P.μ)) := by
    have : σ ^ n * (w / (w + P.μ)) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg hσ0 n) hwq.le) hσn
    linarith
  have hν2 : P.μ - σ ^ n * w + w ≠ 0 := by
    have : (w + P.μ) * (1 - σ ^ n * (w / (w + P.μ))) = P.μ - σ ^ n * w + w := by
      field_simp
      ring
    rw [← this]
    positivity
  have hsum : ∑ k ∈ Finset.range n, stageRatio n (schemeB n P w) k =
      ∑ k ∈ Finset.range n, σ ^ k :=
    Finset.sum_congr rfl fun k hk => schemeB_stageRatio w (Finset.mem_range.1 hk)
  have hgeom : (∑ k ∈ Finset.range n, σ ^ k) * (P.μ / (P.δ + P.μ)) = 1 - σ ^ n := by
    have := geom_sum_mul σ n
    have h1 : P.μ / (P.δ + P.μ) = 1 - σ := by
      rw [hσ]
      field_simp
      ring
    rw [h1]
    linarith
  have hlast : stageRatio n (schemeB n P w) (n - 1) = σ ^ (n - 1) :=
    schemeB_stageRatio w (by omega)
  have hwane : wane (schemeB n P w) (n - 1) = P.δ := by
    simp [schemeB_wane, show n - 1 ≠ n by omega]
  have hout : outRate n (schemeB n P w) n = w + P.μ := by
    simp [outRate, schemeB_boost]
  have hbn : boost (schemeB n P w) n = w := by simp [schemeB_boost]
  have hpow : P.δ * σ ^ (n - 1) = (P.δ + P.μ) * σ ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ, hσ]
    field_simp
  have hden : outRate n (schemeB n P w) n * ∑ k ∈ Finset.range n, stageRatio n (schemeB n P w) k +
      wane (schemeB n P w) (n - 1) * stageRatio n (schemeB n P w) (n - 1) =
      (P.δ + P.μ) / P.μ * ((w + P.μ) * (1 - σ ^ n * (w / (w + P.μ)))) := by
    rw [hout, hsum, hwane, hlast, hpow]
    have hS : ∑ k ∈ Finset.range n, σ ^ k = (1 - σ ^ n) * ((P.δ + P.μ) / P.μ) := by
      rw [← hgeom]
      field_simp
    rw [hS]
    field_simp
    ring
  have hfirst : dfeFirst n (schemeB n P w) =
      (1 - σ ^ n * (w / (w + P.μ)))⁻¹ * (P.μ / (P.δ + P.μ)) * (w / (w + P.μ)) := by
    rw [dfeFirst, hden, hbn]
    field_simp
  unfold dfeStage
  split_ifs with hkn
  · rw [schemeB_stageRatio w hkn, hfirst]
    ring
  · rw [hfirst, hwane, hlast, hout, hpow]
    simp only [schemeB_μ]
    have hν3 : -(σ ^ n * w) + w + P.μ ≠ 0 := by
      intro h; apply hν2; linarith
    field_simp
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ hν3

private theorem sum_beta_dfeStage_schemeB (hδ : 0 ≤ P.δ) (hμ : 0 < P.μ) (hn : 0 < n) {w : ℝ}
    (hw : 0 ≤ w) :
    ∑ i : Fin (n + 1), P.β i * dfeStage n (schemeB n P w) i =
      (P.μ * P.β n + P.μ / (P.δ + P.μ) *
          (∑ k ∈ Finset.range n, P.β k * (P.δ / (P.δ + P.μ)) ^ k) * w) /
        (P.μ + (1 - (P.δ / (P.δ + P.μ)) ^ n) * w) := by
  set σ := P.δ / (P.δ + P.μ) with hσ
  have hdμ : 0 < P.δ + P.μ := by linarith
  have hwμ : 0 < w + P.μ := by linarith
  have hσ0 : 0 ≤ σ := div_nonneg hδ hdμ.le
  have hσ1 : σ < 1 := (div_lt_one hdμ).2 (by linarith)
  have hσn : σ ^ n < 1 := pow_lt_one₀ hσ0 hσ1 hn.ne'
  have hD : 0 < P.μ + (1 - σ ^ n) * w := by nlinarith
  have hν : (1 - σ ^ n * (w / (w + P.μ))) = (P.μ + (1 - σ ^ n) * w) / (w + P.μ) := by
    field_simp
    ring
  set c := (1 - σ ^ n * (w / (w + P.μ)))⁻¹ * (P.μ / (P.δ + P.μ)) * (w / (w + P.μ)) with hc
  have hS : ∀ k ∈ Finset.range n,
      P.β k * dfeStage n (schemeB n P w) k = c * (P.β k * σ ^ k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have := dfeStage_schemeB hδ hμ hn hw hk'.le
    simp only [hk', ite_true] at this
    rw [this, hc]
    ring
  have hlast := dfeStage_schemeB hδ hμ hn hw (n := n) (P := P) le_rfl
  simp only [lt_irrefl, ite_false] at hlast
  rw [sum_fin_eq_range (fun k => P.β k * dfeStage n (schemeB n P w) k), Finset.sum_range_succ,
    Finset.sum_congr rfl hS, ← Finset.mul_sum, hlast, hc, ← hσ, hν]
  field_simp
  ring

/-- **Reproduction number when only the least-immune stage is boosted.** If `δ ≥ 0`, `μ > 0`,
`n ≥ 1` and `w ≥ 0`, write `σ = δ / (δ + μ)` and `A = (μ / (δ + μ)) * ∑_{k < n} β k * σ^k`. Then
`R0 n (schemeB n P w) = (μ * β n + A * w) / ((μ + (1 - σ^n) * w) * (r + μ))`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), proof of Theorem
3.2 (c) (the threshold `T` as a function of `ξ = ω_n / (ω_n + μ)`, before Eq. (3.15)). -/
theorem R0_schemeB (hδ : 0 ≤ P.δ) (hμ : 0 < P.μ) (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w) :
    R0 n (schemeB n P w) =
      (P.μ * P.β n + P.μ / (P.δ + P.μ) *
          (∑ k ∈ Finset.range n, P.β k * (P.δ / (P.δ + P.μ)) ^ k) * w) /
        ((P.μ + (1 - (P.δ / (P.δ + P.μ)) ^ n) * w) * (P.r + P.μ)) := by
  rw [R0]
  simp only [schemeB_β, schemeB_r, schemeB_μ]
  rw [sum_beta_dfeStage_schemeB hδ hμ hn hw, div_div]

/-- **Boosting the least-immune stage lowers the reproduction number.** For admissible parameters
(`Admissible n P`) with `n ≥ 1`, `β i ≤ β n` for every `i ≤ n` and `β 0 < β n`, the map
`w ↦ R0 n (schemeB n P w)` is strictly decreasing on `[0, ∞)`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (c). -/
theorem strictAntiOn_R0_schemeB (hP : Admissible n P) (hn : 0 < n)
    (hβ : ∀ i ≤ n, P.β i ≤ P.β n) (hβ0 : P.β 0 < P.β n) :
    StrictAntiOn (fun w => R0 n (schemeB n P w)) (Ici 0) := by
  have hδ := hP.δ_nonneg
  have hμ := hP.μ_pos
  have hrμ : 0 < P.r + P.μ := by linarith [hP.r_nonneg]
  set σ := P.δ / (P.δ + P.μ) with hσ
  have hdμ : 0 < P.δ + P.μ := by linarith
  have hσ0 : 0 ≤ σ := div_nonneg hδ hdμ.le
  have hσ1 : σ < 1 := (div_lt_one hdμ).2 (by linarith)
  have hσn : σ ^ n < 1 := pow_lt_one₀ hσ0 hσ1 hn.ne'
  set A := P.μ / (P.δ + P.μ) * ∑ k ∈ Finset.range n, P.β k * σ ^ k with hA
  have hgeom : P.μ / (P.δ + P.μ) * ∑ k ∈ Finset.range n, σ ^ k = 1 - σ ^ n := by
    have := geom_sum_mul σ n
    have h1 : P.μ / (P.δ + P.μ) = 1 - σ := by
      rw [hσ]
      field_simp
      ring
    rw [h1]
    linarith
  have hAc : A < (1 - σ ^ n) * P.β n := by
    rw [← hgeom, hA, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (div_pos hμ hdμ)
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨0, Finset.mem_range.2 hn, by simpa using hβ0⟩
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    nlinarith [hβ k hk', pow_nonneg hσ0 k]
  intro w₁ hw₁ w₂ hw₂ hlt
  simp only [mem_Ici] at hw₁ hw₂
  simp only [R0_schemeB hδ hμ hn hw₁, R0_schemeB hδ hμ hn hw₂, ← hσ, ← hA]
  have hD₁ : 0 < P.μ + (1 - σ ^ n) * w₁ := by nlinarith
  have hD₂ : 0 < P.μ + (1 - σ ^ n) * w₂ := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos hD₂ hrμ) (mul_pos hD₁ hrμ)]
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hAc), mul_pos hμ hrμ]

/-- **Boosting the least-immune stage beats boosting the others.** For admissible parameters
(`Admissible n P`) with `n ≥ 1`, `β i ≤ β n` for every `i ≤ n` and `β 0 < β n`, every booster rate
`w > 0` gives `R0 n (schemeB n P w) < β n / (r + μ)`, the reproduction number when the last stage is
not boosted (`R0_of_p_last_eq_zero`).

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (c). -/
theorem R0_schemeB_lt (hP : Admissible n P) (hn : 0 < n) (hβ : ∀ i ≤ n, P.β i ≤ P.β n)
    (hβ0 : P.β 0 < P.β n) {w : ℝ} (hw : 0 < w) :
    R0 n (schemeB n P w) < P.β n / (P.r + P.μ) := by
  have h0 : R0 n (schemeB n P 0) = P.β n / (P.r + P.μ) := by
    rw [R0_schemeB hP.δ_nonneg hP.μ_pos hn le_rfl]
    simp only [mul_zero, add_zero]
    exact mul_div_mul_left _ _ hP.μ_pos.ne'
  rw [← h0]
  exact strictAntiOn_R0_schemeB hP hn hβ hβ0 (mem_Ici.2 le_rfl) (mem_Ici.2 hw.le) hw

/-- **Reproduction number without waning.** If `μ > 0`, `n ≥ 1`, `δ = 0` and `w ≥ 0`, then
`R0 n (schemeB n P w) = (w * β 0 + μ * β n) / ((w + μ) * (r + μ))`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eqs.
(3.7)–(3.8), and Theorem 3.2 (d). -/
theorem R0_schemeB_waning_zero (hμ : 0 < P.μ) (hn : 0 < n) (hδ : P.δ = 0) {w : ℝ}
    (hw : 0 ≤ w) :
    R0 n (schemeB n P w) = (w * P.β 0 + P.μ * P.β n) / ((w + P.μ) * (P.r + P.μ)) := by
  rw [R0_schemeB hδ.ge hμ hn hw, hδ]
  have hsum : ∑ k ∈ Finset.range n, P.β k * (0 / (0 + P.μ)) ^ k = P.β 0 := by
    rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h => absurd
      (Finset.mem_range.2 hn) h)]
    simp
  rw [hsum]
  have hμ' : P.μ ≠ 0 := hμ.ne'
  simp only [zero_div, zero_add, ne_eq, hn.ne', not_false_eq_true, zero_pow, sub_zero, one_mul,
    div_self hμ']
  ring_nf

/-- **Slow-waning limit of the reproduction number.** If `μ > 0`, `n ≥ 1`, `w ≥ 0` and `r + μ > 0`,
then `R0 n (schemeB n { P with δ := d } w)` tends to `(w * β 0 + μ * β n) / ((w + μ) * (r + μ))` as
the waning rate `d` tends to `0` through nonnegative values.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.2 (d). -/
theorem tendsto_R0_schemeB (hμ : 0 < P.μ) (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w)
    (hrμ : 0 < P.r + P.μ) :
    Tendsto (fun d => R0 n (schemeB n { P with δ := d } w)) (𝓝[≥] 0)
      (𝓝 ((w * P.β 0 + P.μ * P.β n) / ((w + P.μ) * (P.r + P.μ)))) := by
  set g : ℝ → ℝ := fun d =>
    (P.μ * P.β n + P.μ / (d + P.μ) * (∑ k ∈ Finset.range n, P.β k * (d / (d + P.μ)) ^ k) * w) /
      ((P.μ + (1 - (d / (d + P.μ)) ^ n) * w) * (P.r + P.μ)) with hg
  have hev : (fun d => R0 n (schemeB n { P with δ := d } w)) =ᶠ[𝓝[≥] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact R0_schemeB (P := { P with δ := d }) hd hμ hn hw
  have hg0 : g 0 = (w * P.β 0 + P.μ * P.β n) / ((w + P.μ) * (P.r + P.μ)) := by
    have := R0_schemeB_waning_zero (P := { P with δ := 0 }) hμ hn rfl hw
    rw [R0_schemeB (P := { P with δ := 0 }) le_rfl hμ hn hw] at this
    simpa [hg] using this
  have hμ0 : (0 : ℝ) + P.μ ≠ 0 := by simpa using hμ.ne'
  have hσc : ContinuousAt (fun d : ℝ => d / (d + P.μ)) 0 :=
    continuousAt_id.div (continuousAt_id.add continuousAt_const) hμ0
  have hsc : ContinuousAt (fun d : ℝ => ∑ k ∈ Finset.range n, P.β k * (d / (d + P.μ)) ^ k) 0 :=
    ContinuousAt.comp (g := fun s : ℝ => ∑ k ∈ Finset.range n, P.β k * s ^ k)
      (f := fun d : ℝ => d / (d + P.μ)) (x := 0)
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)).continuousAt hσc
  have hnum : ContinuousAt (fun d : ℝ => P.μ * P.β n +
      P.μ / (d + P.μ) * (∑ k ∈ Finset.range n, P.β k * (d / (d + P.μ)) ^ k) * w) 0 :=
    continuousAt_const.add (((continuousAt_const.div (continuousAt_id.add continuousAt_const)
      hμ0).mul hsc).mul continuousAt_const)
  have hden : ContinuousAt (fun d : ℝ => (P.μ + (1 - (d / (d + P.μ)) ^ n) * w) *
      (P.r + P.μ)) 0 :=
    (continuousAt_const.add ((continuousAt_const.sub (hσc.pow n)).mul continuousAt_const)).mul
      continuousAt_const
  have hden0 : (P.μ + (1 - (0 / (0 + P.μ)) ^ n) * w) * (P.r + P.μ) ≠ 0 := by
    simp only [zero_div, ne_eq, hn.ne', not_false_eq_true, zero_pow, sub_zero, one_mul]
    exact (mul_pos (by linarith) hrμ).ne'
  have hgc : ContinuousAt g 0 := hnum.div hden hden0
  rw [← hg0]
  exact (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-! ### The prevalence equation of slow waning -/

private theorem prevalenceEquation_mul {w x : ℝ} (hμ : 0 < P.μ) (hw : 0 ≤ w) (hβ0 : 0 ≤ P.β 0)
    (hβn : 0 ≤ P.β n) (hx : 0 ≤ x) :
    prevalenceEquation n P w x * ((P.β 0 * x + P.μ) * (P.β n * x + P.μ + w)) =
      P.β 0 * P.β n * x ^ 2 + (P.β 0 * (P.μ + w) + P.β n * (P.μ + P.r - P.β 0)) * x +
        ((w + P.μ) * (P.μ + P.r) - (P.β 0 * w + P.β n * P.μ)) := by
  have h1 : 0 < P.β 0 * x + P.μ := by nlinarith
  have h2 : 0 < P.β n * x + P.μ + w := by nlinarith
  unfold prevalenceEquation
  field_simp
  ring

/-- **No endemic root under the slow-waning threshold.** If `μ > 0`, `w ≥ 0`, `0 ≤ β 0 ≤ β n` and
`(w + μ) * (μ + r) > β 0 * w + β n * μ`, then `prevalenceEquation n P w x ≠ 0` for every `x ≥ 0`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Lemma 3.6 (no root
in `[0, 1]` in this case) and Remark 3.7. -/
theorem prevalenceEquation_ne_zero {w : ℝ} (hμ : 0 < P.μ) (hw : 0 ≤ w)
    (hβ0 : 0 ≤ P.β 0) (hβ : P.β 0 ≤ P.β n)
    (h : P.β 0 * w + P.β n * P.μ < (w + P.μ) * (P.μ + P.r)) {x : ℝ} (hx : 0 ≤ x) :
    prevalenceEquation n P w x ≠ 0 := by
  intro h0
  have hβn : 0 ≤ P.β n := hβ0.trans hβ
  have key := prevalenceEquation_mul (n := n) (P := P) hμ hw hβ0 hβn hx
  rw [h0, zero_mul] at key
  have hlt : P.β 0 < P.μ + P.r := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [mul_nonneg hβ0 hβn, mul_nonneg (mul_nonneg hβ0 hβn) (sq_nonneg x),
    mul_nonneg (mul_nonneg hβ0 (by linarith : 0 ≤ P.μ + w)) hx,
    mul_nonneg (mul_nonneg hβn (by linarith : 0 ≤ P.μ + P.r - P.β 0)) hx]

/-- **A unique endemic root past the slow-waning threshold.** If `μ > 0`, `r ≥ 0`, `w ≥ 0`,
`0 ≤ β 0 ≤ β n` and `(w + μ) * (μ + r) < β 0 * w + β n * μ`, then `prevalenceEquation n P w` has
exactly one root in `[0, 1]`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Lemma 3.6 and
Remark 3.7. -/
theorem existsUnique_prevalenceEquation {w : ℝ} (hμ : 0 < P.μ) (hr : 0 ≤ P.r) (hw : 0 ≤ w)
    (hβ0 : 0 ≤ P.β 0) (hβ : P.β 0 ≤ P.β n)
    (h : (w + P.μ) * (P.μ + P.r) < P.β 0 * w + P.β n * P.μ) :
    ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ prevalenceEquation n P w x = 0 := by
  have hβn : 0 ≤ P.β n := hβ0.trans hβ
  set N : ℝ → ℝ := fun x => P.β 0 * P.β n * x ^ 2 +
    (P.β 0 * (P.μ + w) + P.β n * (P.μ + P.r - P.β 0)) * x +
      ((w + P.μ) * (P.μ + P.r) - (P.β 0 * w + P.β n * P.μ)) with hN
  have hden : ∀ x, 0 ≤ x → 0 < (P.β 0 * x + P.μ) * (P.β n * x + P.μ + w) := fun x hx => by
    have h1 : 0 < P.β 0 * x + P.μ := by nlinarith
    have h2 : 0 < P.β n * x + P.μ + w := by nlinarith
    positivity
  have hiff : ∀ x, 0 ≤ x → (prevalenceEquation n P w x = 0 ↔ N x = 0) := fun x hx => by
    simp only [hN]
    rw [← prevalenceEquation_mul hμ hw hβ0 hβn hx]
    constructor
    · intro h0
      rw [h0, zero_mul]
    · intro h0
      exact (mul_eq_zero.1 h0).resolve_right (hden x hx).ne'
  have hN0 : N 0 < 0 := by simp only [hN]; nlinarith
  have hN1 : 0 < N 1 := by
    simp only [hN]
    nlinarith [mul_nonneg hβ0 hβn]
  obtain ⟨x, hx, hNx⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, N x = 0 := by
    have hc : ContinuousOn N (Icc 0 1) := by
      simp only [hN]
      fun_prop
    exact intermediate_value_Ioo zero_le_one hc ⟨hN0, hN1⟩
  refine ⟨x, ⟨Ioo_subset_Icc_self hx, (hiff x hx.1.le).2 hNx⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have hNy := (hiff y hy.1).1 hy0
  by_contra hne
  have hsub : (y - x) * (P.β 0 * P.β n * (x + y) +
      (P.β 0 * (P.μ + w) + P.β n * (P.μ + P.r - P.β 0))) = 0 := by
    have : N y - N x = 0 := by rw [hNy, hNx, sub_self]
    simp only [hN] at this
    linear_combination this
  have hsum : P.β 0 * P.β n * (x + y) + (P.β 0 * (P.μ + w) + P.β n * (P.μ + P.r - P.β 0)) = 0 :=
    (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
  have hprod : (w + P.μ) * (P.μ + P.r) - (P.β 0 * w + P.β n * P.μ) =
      P.β 0 * P.β n * x * y := by
    simp only [hN] at hNx
    linear_combination hNx - x * hsum
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hβ0 hβn) hx.1.le) hy.1]

/-! ### The components of the vector field -/

private theorem stages_eq (x : Unit ⊕ Fin (n + 1) → ℝ) :
    (fun j : Fin (n + 1) => x (.inr j)) = fun j : Fin (n + 1) =>
      if h : (j : ℕ) < n + 1 then x (.inr ⟨j, h⟩) else 0 := by
  funext j
  simp [j.isLt]

/-- **Most-immune stage of the vector field.** If `n ≥ 1` and `p 0 = 0`, the `S_0` component of
`field n P x` is `∑_{j ≥ 1} ω_j S_j - δ S_0 + r I - β_0 I S_0 - μ S_0`, where `I = x (.inl ())`,
`S_j = x (.inr j)` and `ω_j = boost P j`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, the
first line of system (2.1). -/
theorem field_inr_zero (hn : 0 < n) (hp0 : P.p 0 = 0) (x : Unit ⊕ Fin (n + 1) → ℝ) :
    field n P x (.inr 0) =
      ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else boost P j * x (.inr j)) -
        P.δ * x (.inr 0) + P.r * x (.inl ()) - P.β 0 * x (.inl ()) * x (.inr 0) -
          P.μ * x (.inr 0) := by
  have hR : ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else boost P j * x (.inr j)) =
      ∑ k ∈ Finset.range (n + 1), (if k ≠ 0 then boost P k *
        (if h : k < n + 1 then x (.inr ⟨k, h⟩) else 0) else 0) := by
    rw [← sum_fin_eq_range (fun k => if k ≠ 0 then boost P k *
      (if h : k < n + 1 then x (.inr ⟨k, h⟩) else 0) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) = 0 <;> simp [hj, j.isLt]
  rw [hR]
  simp only [field, Sum.elim_inr]
  rw [stages_eq, suscMatrix_mulVec (fun k : ℕ => if h : k < n + 1 then x (.inr ⟨k, h⟩) else 0)]
  have h0n : (0 : ℕ) ≠ n := by omega
  simp [h0n, outRate, hn, boost, wane, hp0]
  ring

/-- **Intermediate stages of the vector field.** For `0 < i < n`, the `S_i` component of
`field n P x` is `-ω_i S_i + δ_{i-1} S_{i-1} - δ_i S_i - β_i I S_i - μ S_i`, where
`I = x (.inl ())`, `S_j = x (.inr j)`, `ω_j = boost P j` and `δ_j = wane P j`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, the
second line of system (2.1) with Eq. (2.2). -/
theorem field_inr_of_lt (x : Unit ⊕ Fin (n + 1) → ℝ) {i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    field n P x (.inr ⟨i, by omega⟩) =
      -boost P i * x (.inr ⟨i, by omega⟩) + wane P (i - 1) * x (.inr ⟨i - 1, by omega⟩) -
        wane P i * x (.inr ⟨i, by omega⟩) - P.β i * x (.inl ()) * x (.inr ⟨i, by omega⟩) -
          P.μ * x (.inr ⟨i, by omega⟩) := by
  simp only [field, Sum.elim_inr]
  rw [stages_eq, suscMatrix_mulVec (fun k : ℕ => if h : k < n + 1 then x (.inr ⟨k, h⟩) else 0)]
  have h1 : i ≠ 0 := by omega
  have h2 : i ≠ n := by omega
  have h3 : i < n + 1 := by omega
  have h4 : i - 1 < n + 1 := by omega
  simp only [h1, h2, ite_false, add_zero, outRate, hin, ite_true, h3, h4, dite_true]
  ring

/-- **Least-immune stage of the vector field.** If `n ≥ 1`, the `S_n` component of `field n P x` is
`μ - ω_n S_n + δ_{n-1} S_{n-1} - β_n I S_n - μ S_n`, where `I = x (.inl ())`, `S_j = x (.inr j)`,
`ω_j = boost P j` and `δ_j = wane P j`.

Source: S. Elgart, *A perturbative approach to the analysis of many-compartment models
characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 2.1, the
third line of system (2.1) with Eq. (2.2). -/
theorem field_inr_last (hn : 0 < n) (x : Unit ⊕ Fin (n + 1) → ℝ) :
    field n P x (.inr (Fin.last n)) =
      P.μ - boost P n * x (.inr (Fin.last n)) + wane P (n - 1) * x (.inr ⟨n - 1, by omega⟩) -
        P.β n * x (.inl ()) * x (.inr (Fin.last n)) - P.μ * x (.inr (Fin.last n)) := by
  simp only [field, Sum.elim_inr]
  rw [stages_eq, suscMatrix_mulVec (fun k : ℕ => if h : k < n + 1 then x (.inr ⟨k, h⟩) else 0)]
  have h1 : n ≠ 0 := by omega
  have h4 : n - 1 < n + 1 := by omega
  simp only [Fin.val_last, h1, ite_false, ite_true, add_zero, outRate, lt_irrefl,
    show n < n + 1 by omega, h4, dite_true]
  simp only [Fin.last]
  ring

end Domains.Biology.Epidemiology.StagedWaningImmunity
