/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
import MathlibExt.LinearAlgebra.Matrix.MetzlerDecayCertificate
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronBounds

/-!
# Minimax growth rate of a metapopulation epidemic

A population is divided into finitely many groups `ι`. Susceptibles are distributed over the groups
by an irreducible migration process with stationary distribution `π`, infectives migrate with an
irreducible rate matrix `Q`, and in group `i` infectives infect at rate `β i π i` and recover at
rate `γ i`. The early epidemic is approximated by a multitype branching process whose mean matrix
semigroup has generator `A(π, Q) = diag(β) diag(π) - diag(γ) + Q` (`meanGenerator`); its growth
rate `τ(π, Q)` is the dominant eigenvalue of `A(π, Q)` (`growthRate`). The susceptibles choose `π`
in the relative interior `𝒮` of the simplex (`susceptibleDistributions`) to minimise `τ`, and the
infectives choose `Q` among the irreducible rate matrices `𝒬` (`migrationRateMatrices`) to
maximise it.

## Main results

* `minimax_growthRate`: with `χ = (1 - ∑ j, γ j / β j) (∑ j, 1 / β j)⁻¹` (`minimaxRate`) and
  `π*_i = (γ_i + χ) / β_i` (`optimalDistribution`), if `γ i > -χ` for every `i`, then `π* ∈ 𝒮` and
  the rate matrix `Q*` with `Q*_ij = 1 / β_j` for `i ≠ j` (`saddleMigration`) gives the saddle
  point `τ(π, Q*) ≥ τ(π*, Q*) = τ(π*, Q) = χ`; if every `γ i` is positive and `χ < 0`, then
  `inf_π sup_Q τ(π, Q) < 0`; and equal recovery rates `γ i = g` satisfy the condition, with
  `χ = (∑ j, 1 / β j)⁻¹ - g`.

## Implementation notes

* `growthRate β γ π Q` is the largest real part of a complex eigenvalue of `A(π, Q)`. For
  `Q ∈ 𝒬`, `A(π, Q)` has nonnegative off-diagonal entries and strongly connected off-diagonal
  support, so by the Perron–Frobenius theorem for such matrices
  (`MetaMathlibExt.Matrix.IsSupportIrreducible.exists_perron`) this is the eigenvalue with left
  and right eigenvectors with positive entries (`exists_perron_growthRate`), and any eigenvector
  with positive entries has it as its eigenvalue (`growthRate_eq_of_mulVec_eq_smul`).
* The proof is not the source's, which uses the strict convexity of `τ(·, Q)` (Friedland) and its
  derivative. Since every row of `diag(β) diag(π*) - diag(γ)` equals `χ`, `A(π*, Q) 𝟏 = χ 𝟏` and
  `τ(π*, Q) = χ`. For the lower bound, `s_i = 1 / β_i` is stationary for `Q*`, and
  `MetaMathlibExt.Matrix.sum_mul_le_mul_sum_of_mulVec_eq_smul` (the Perron root of `diag(d) + Q`
  is at least the `s`-average of `d`) gives
  `τ(π, Q*) ∑ i, s i ≥ ∑ i, s i (β i π i - γ i) = 1 - ∑ i, γ i / β i`, so `τ(π, Q*) ≥ χ`. For the
  second item, at `π̃_i ∝ γ_i / β_i` the growth rate is at most the largest row sum of
  `A(π̃, Q)` (`Matrix.exists_re_le_sum_row_of_mem_spectrum`), which is a row of
  `diag(β) diag(π̃) - diag(γ)` and is negative when `χ < 0` and every `γ i > 0`.
* The second item needs every recovery rate to be positive: if `γ k = 0`, then for every `π ∈ 𝒮`
  the rate matrices `Q` with small rates out of `k` give growth rates close to `β k π k > 0`
  (`le_growthRate`, from `MetaMathlibExt.Matrix.diag_le_of_vecMul_eq_smul`: a diagonal entry is
  at most the Perron root), so the infimum of the suprema is at least `0`, even when `χ < 0`. The
  test module checks this for two groups. The first item holds for all real recovery rates with
  `γ i > -χ`.
* The contact rates are positive throughout, so that `1 / β j` is defined.
* Also proved, without documentation: `tendsto_log_sum_div_growthRate`, the expected numbers of
  infectives, defined as the solutions of `m' = m A(π, Q)` from a nonnegative nonzero initial
  vector, have total growing at the rate `τ(π, Q)` (for `Q ∈ 𝒬`); and
  `vecMul_admission_eq_zero`, admission controls at the group borders that satisfy detailed
  balance `R j i * p j i * ν j = R i j * p i j * ν i` with a distribution `ν` make `ν` stationary
  for the controlled migration, which applies to anyone crossing a border, infected or not.

## References

* R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
  migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
  version read): §2 (the branching-process model, the saddle-point formulation and the border
  controls), §2.1 (the mean matrix semigroup, Theorem 2.1, the remark after it on equal recovery
  rates, and Corollary 2.2).
-/

@[expose] public section

open Finset Filter Topology Matrix
open scoped Matrix

namespace Domains.Biology.Epidemiology.MetapopulationMinimax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The model -/

/-- **Distributions of susceptibles in a metapopulation.** The relative interior $\mathcal{S}$ of
the probability simplex on the groups: the vectors $\pi$ with $\pi_i > 0$ for every group $i$ and
$\sum_i \pi_i = 1$.

Source: R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
version read), §2. -/
def susceptibleDistributions : Set (ι → ℝ) := {π | (∀ i, 0 < π i) ∧ ∑ i, π i = 1}

/-- **Irreducible migration rate matrices of a metapopulation.** The set $\mathcal{Q}$ of rate
matrices of irreducible Markov processes on the groups: the real matrices $Q$ with $Q_{ij} \ge 0$
for $i \ne j$ and every row summing to zero, whose off-diagonal support is strongly connected.

Source: R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
version read), §2. -/
def migrationRateMatrices : Set (Matrix ι ι ℝ) :=
  {Q | (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 0) ∧
    MetaMathlibExt.Matrix.IsSupportIrreducible Q}

/-- **Generator of the mean matrix semigroup of a metapopulation epidemic.** For the contact rates
$\beta$, the recovery rates $\gamma$, a distribution $\pi$ of susceptibles and a migration rate
matrix $Q$ of the infectives,
$A(\pi, Q) = \mathrm{diag}(\beta)\,\mathrm{diag}(\pi) - \mathrm{diag}(\gamma) + Q$.

Source: introduced here, for the generator $A(\pi, Q)$ of the mean matrix semigroup of
R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
version read), §2.1, which is stated there for a distribution of susceptibles in the relative
interior of the simplex, an irreducible migration rate matrix, and the contact and recovery rates
of the groups. -/
def meanGenerator (β γ π : ι → ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal β * diagonal π - diagonal γ + Q

/-- **Growth rate of a metapopulation epidemic.** For contact rates $\beta$, recovery rates
$\gamma$, a vector $\pi$ and a real matrix $Q$ on the groups, $\tau(\pi, Q)$ is the largest real
part of a complex eigenvalue of the generator $A(\pi, Q)$ (`meanGenerator`).

Source: introduced here, for the dominant eigenvalue $\tau(\pi, Q)$ of $A(\pi, Q)$ of
R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
version read), §2.1, which is stated there for a distribution of susceptibles in the relative
interior of the simplex and an irreducible migration rate matrix, with left and right
eigenvectors with positive entries. -/
noncomputable def growthRate (β γ π : ι → ℝ) (Q : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ ((meanGenerator β γ π Q).map (algebraMap ℝ ℂ)))

/-- **Minimax growth rate of a metapopulation epidemic.** For contact rates $\beta$ and recovery
rates $\gamma$ on the groups,
$\chi(\beta, \gamma) = \big(1 - \sum_j \gamma_j / \beta_j\big)\big(\sum_j 1 / \beta_j\big)^{-1}$,
with $x / 0$ and $0^{-1}$ read as $0$.

Source: introduced here, for $\chi(\beta, \gamma)$ of R. McVinish, P. K. Pollett and A. Shausan,
"Limiting the spread of disease through altered migration patterns", J. Theor. Biol. 393 (2016),
60–66; numbering of arXiv:1508.00293v2 (the version read), Theorem 2.1, which is stated there for
the contact and recovery rates of the groups. -/
noncomputable def minimaxRate (β γ : ι → ℝ) : ℝ :=
  (1 - ∑ j, γ j / β j) * (∑ j, (β j)⁻¹)⁻¹

/-- **Minimax distribution of susceptibles in a metapopulation.** For contact rates $\beta$ and
recovery rates $\gamma$ on the groups, $\pi^*_i = (\gamma_i + \chi(\beta, \gamma)) / \beta_i$,
with $\chi(\beta, \gamma)$ the minimax growth rate (`minimaxRate`) and $x / 0$ read as $0$.

Source: introduced here, for $\pi^*$ of R. McVinish, P. K. Pollett and A. Shausan, "Limiting the
spread of disease through altered migration patterns", J. Theor. Biol. 393 (2016), 60–66;
numbering of arXiv:1508.00293v2 (the version read), Theorem 2.1, which is stated there for the
contact and recovery rates of the groups. -/
noncomputable def optimalDistribution (β γ : ι → ℝ) : ι → ℝ :=
  fun i => (γ i + minimaxRate β γ) / β i

/-- **Saddle-point migration of infectives in a metapopulation.** For contact rates $\beta$ on the
groups, the matrix $Q^*$ with $Q^*_{ij} = 1 / \beta_j$ for $i \ne j$ and diagonal entries
$Q^*_{ii} = -\sum_{k \ne i} 1 / \beta_k$, which make every row sum to zero, with $1 / 0$ read as
$0$.

Source: introduced here, for $Q^*$ of R. McVinish, P. K. Pollett and A. Shausan, "Limiting the
spread of disease through altered migration patterns", J. Theor. Biol. 393 (2016), 60–66;
numbering of arXiv:1508.00293v2 (the version read), proof of Theorem 2.1, which is stated there
as an irreducible migration rate matrix with off-diagonal entries $1 / \beta_j$, for the contact
rates of the groups. -/
noncomputable def saddleMigration (β : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then -∑ k ∈ univ.erase i, (β k)⁻¹ else (β j)⁻¹

/-! ### The generator and its Perron root -/

theorem meanGenerator_apply (β γ π : ι → ℝ) (Q : Matrix ι ι ℝ) (i j : ι) :
    meanGenerator β γ π Q i j = (if i = j then β i * π i - γ i else 0) + Q i j := by
  by_cases h : i = j
  · subst h
    simp [meanGenerator, diagonal_mul_diagonal]
  · simp [meanGenerator, diagonal_mul_diagonal, h]

private theorem meanGenerator_mulVec (β γ π : ι → ℝ) (Q : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (meanGenerator β γ π Q *ᵥ v) i = (β i * π i - γ i) * v i + ∑ j, Q i j * v j := by
  simp only [mulVec, dotProduct, meanGenerator_apply, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]

private theorem metzler_meanGenerator {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) (i j : ι) (hij : i ≠ j) :
    0 ≤ meanGenerator β γ π Q i j := by
  rw [meanGenerator_apply, ite_eq_right hij, zero_add]
  exact hQ.1 i j hij

private theorem isSupportIrreducible_meanGenerator {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) :
    MetaMathlibExt.Matrix.IsSupportIrreducible (meanGenerator β γ π Q) :=
  .of_reachable (r := fun k l => k ≠ l ∧ Q k l ≠ 0) hQ.2.2 fun k l h => ⟨h.1, by
    rw [meanGenerator_apply, ite_eq_right h.1, zero_add]
    exact h.2⟩

-- For an irreducible migration rate matrix `Q`, the growth rate is the eigenvalue of `A(π, Q)`
-- for any eigenvector with positive entries.
theorem growthRate_eq_of_mulVec_eq_smul [Nonempty ι] {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : meanGenerator β γ π Q *ᵥ v = r • v) : growthRate β γ π Q = r := by
  have hirr := isSupportIrreducible_meanGenerator (β := β) (γ := γ) (π := π) hQ
  have hW := metzler_meanGenerator (β := β) (γ := γ) (π := π) hQ
  obtain ⟨r', u, w, hu, -, -, huA⟩ := hirr.exists_perron hW
  have huv : u ⬝ᵥ v ≠ 0 :=
    (Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty).ne'
  have hr : r = r' := MetaMathlibExt.Matrix.eigenvalue_eq_of_dotProduct_ne_zero huv hAv huA
  subst hr
  have hv0 : v ≠ 0 := fun h => (hv (Classical.arbitrary ι)).ne' (by simp [h])
  refine IsGreatest.csSup_eq ⟨⟨r, MetaMathlibExt.Matrix.mem_spectrum_of_mulVec_eq_smul hv0 hAv,
    by simp⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hirr.re_le_of_mem_spectrum hW hu huA hμ

-- For an irreducible migration rate matrix `Q`, the growth rate is the Perron root of `A(π, Q)`:
-- it has left and right eigenvectors with positive entries.
theorem exists_perron_growthRate [Nonempty ι] {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) :
    ∃ u v : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      meanGenerator β γ π Q *ᵥ v = growthRate β γ π Q • v ∧
      u ᵥ* meanGenerator β γ π Q = growthRate β γ π Q • u := by
  obtain ⟨r, u, v, hu, hv, hAv, huA⟩ :=
    (isSupportIrreducible_meanGenerator (β := β) (γ := γ) (π := π) hQ).exists_perron
      (metzler_meanGenerator hQ)
  rw [growthRate_eq_of_mulVec_eq_smul hQ hv hAv]
  exact ⟨u, v, hu, hv, hAv, huA⟩

-- For an irreducible migration rate matrix `Q`, the growth rate is at least every diagonal entry
-- of `A(π, Q)`.
theorem le_growthRate [Nonempty ι] {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) (k : ι) :
    β k * π k - γ k + Q k k ≤ growthRate β γ π Q := by
  obtain ⟨u, -, hu, -, -, huA⟩ := exists_perron_growthRate (β := β) (γ := γ) (π := π) hQ
  have h := MetaMathlibExt.Matrix.diag_le_of_vecMul_eq_smul (metzler_meanGenerator hQ) hu huA k
  rwa [meanGenerator_apply, ite_eq_left rfl] at h

private theorem meanGenerator_eq_diagonal_add (β γ π : ι → ℝ) (Q : Matrix ι ι ℝ) :
    meanGenerator β γ π Q = diagonal (fun i => β i * π i - γ i) + Q := by
  ext i j
  rw [meanGenerator_apply, Matrix.add_apply, diagonal_apply]

/-- For an irreducible migration rate matrix `Q`, a stationary weighting `s ≥ 0` of `Q` bounds
the growth rate below: `∑ i, s i (β i π i - γ i) ≤ τ(π, Q) ∑ i, s i`. -/
private theorem sum_le_growthRate_mul [Nonempty ι] {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hsQ : s ᵥ* Q = 0) :
    ∑ i, s i * (β i * π i - γ i) ≤ growthRate β γ π Q * ∑ i, s i := by
  obtain ⟨-, v, -, hv, hAv, -⟩ := exists_perron_growthRate (β := β) (γ := γ) (π := π) hQ
  rw [meanGenerator_eq_diagonal_add] at hAv
  exact MetaMathlibExt.Matrix.sum_mul_le_mul_sum_of_mulVec_eq_smul hQ.1 hQ.2.1 hs hsQ _ hv hAv

/-! ### The saddle point -/

omit [DecidableEq ι] in
private theorem sum_inv_pos [Nonempty ι] {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    0 < ∑ j, (β j)⁻¹ :=
  Finset.sum_pos (fun j _ => inv_pos.mpr (hβ j)) Finset.univ_nonempty

theorem saddleMigration_mem [Nonempty ι] {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    saddleMigration β ∈ migrationRateMatrices := by
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · simp only [saddleMigration, hij, ↓reduceIte]
    exact (inv_pos.mpr (hβ j)).le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ univ.erase i, saddleMigration β i j = ∑ j ∈ univ.erase i, (β j)⁻¹ :=
      Finset.sum_congr rfl fun j hj => by
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [saddleMigration, hne, ↓reduceIte]
    rw [hrest]
    simp only [saddleMigration, ↓reduceIte]
    ring
  · refine MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero fun i j hij => ?_
    simp only [saddleMigration, hij, ↓reduceIte]
    exact (inv_pos.mpr (hβ j)).ne'

private theorem vecMul_saddleMigration {β : ι → ℝ} :
    (fun i => (β i)⁻¹) ᵥ* saddleMigration β = 0 := by
  funext j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ univ.erase j, (β i)⁻¹ * saddleMigration β i j =
      ∑ i ∈ univ.erase j, (β j)⁻¹ * (β i)⁻¹ :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp only [saddleMigration, hne, ↓reduceIte]
      ring
  rw [hrest, ← Finset.mul_sum]
  simp only [saddleMigration, ↓reduceIte]
  ring

omit [DecidableEq ι] in
private theorem optimalDistribution_mem [Nonempty ι] {β γ : ι → ℝ} (hβ : ∀ i, 0 < β i)
    (hγ : ∀ i, -minimaxRate β γ < γ i) : optimalDistribution β γ ∈ susceptibleDistributions := by
  refine ⟨fun i => div_pos (by linarith [hγ i]) (hβ i), ?_⟩
  have hB := sum_inv_pos hβ
  have hsum : ∑ i, optimalDistribution β γ i =
      ∑ i, γ i / β i + minimaxRate β γ * ∑ i, (β i)⁻¹ := by
    simp only [optimalDistribution, add_div, Finset.sum_add_distrib,
      div_eq_mul_inv (minimaxRate β γ), ← Finset.mul_sum]
  rw [hsum, minimaxRate, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one]
  ring

private theorem meanGenerator_optimal_mulVec_one {β γ : ι → ℝ} (hβ : ∀ i, 0 < β i)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ migrationRateMatrices) :
    meanGenerator β γ (optimalDistribution β γ) Q *ᵥ (fun _ => 1) =
      minimaxRate β γ • fun _ => 1 := by
  funext i
  rw [meanGenerator_mulVec]
  simp only [mul_one, Pi.smul_apply, smul_eq_mul, optimalDistribution]
  rw [hQ.2.1 i, add_zero, mul_div_cancel₀ _ (hβ i).ne']
  ring

private theorem growthRate_optimal [Nonempty ι] {β γ : ι → ℝ} (hβ : ∀ i, 0 < β i)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ migrationRateMatrices) :
    growthRate β γ (optimalDistribution β γ) Q = minimaxRate β γ :=
  growthRate_eq_of_mulVec_eq_smul hQ (fun _ => one_pos) (meanGenerator_optimal_mulVec_one hβ hQ)

private theorem minimaxRate_le_growthRate [Nonempty ι] {β γ π : ι → ℝ} (hβ : ∀ i, 0 < β i)
    (hπ : π ∈ susceptibleDistributions) :
    minimaxRate β γ ≤ growthRate β γ π (saddleMigration β) := by
  have h := sum_le_growthRate_mul (β := β) (γ := γ) (π := π) (saddleMigration_mem hβ)
    (s := fun i => (β i)⁻¹) (fun i => (inv_pos.mpr (hβ i)).le) vecMul_saddleMigration
  have hB := sum_inv_pos hβ
  have hlhs : ∑ i, (β i)⁻¹ * (β i * π i - γ i) = 1 - ∑ j, γ j / β j := by
    rw [← hπ.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp [(hβ i).ne']
  rw [hlhs] at h
  rw [minimaxRate, ← div_eq_mul_inv, div_le_iff₀ hB]
  exact h

/-- **Minimax growth rate of a metapopulation epidemic under adversarial migration.** Let $\beta$
be positive contact rates and $\gamma$ recovery rates on a nonempty finite set of groups, and
write $\mathcal{S}$ for `susceptibleDistributions`, $\mathcal{Q}$ for `migrationRateMatrices`,
$\chi$ for `minimaxRate β γ`, $\pi^*$ for `optimalDistribution β γ`, $Q^*$ for
`saddleMigration β` and $\tau$ for `growthRate β γ`.
1. If $\gamma_i > -\chi$ for every group $i$, then $\pi^* \in \mathcal{S}$, $Q^* \in \mathcal{Q}$,
   and $\tau(\pi, Q^*) \ge \tau(\pi^*, Q^*) = \tau(\pi^*, Q) = \chi$ for all $\pi \in \mathcal{S}$
   and $Q \in \mathcal{Q}$.
2. If every $\gamma_i$ is positive and $\chi < 0$, then
   $\inf_{\pi \in \mathcal{S}} \sup_{Q \in \mathcal{Q}} \tau(\pi, Q) < 0$, with the infimum and the
   supremum taken in the extended reals.
3. If $\gamma_i = g$ for every group $i$, then $\gamma_i > -\chi$ for every $i$ and
   $\chi = \big(\sum_j 1 / \beta_j\big)^{-1} - g$.

Source's version: Theorem 2.1 (item 1) and Corollary 2.2 (item 2) are stated for the model, whose
recovery rates are nonnegative, and the remark between them gives item 3. Item 2 assumes every
recovery rate positive.

Source: R. McVinish, P. K. Pollett and A. Shausan, "Limiting the spread of disease through altered
migration patterns", J. Theor. Biol. 393 (2016), 60–66; numbering of arXiv:1508.00293v2 (the
version read), §2.1, Theorem 2.1, Corollary 2.2 and the remark between them; item 1 for recovery
rates of any sign and item 3 for a negative common rate are derived here. -/
theorem minimax_growthRate [Nonempty ι] {β γ : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    ((∀ i, -minimaxRate β γ < γ i) →
      optimalDistribution β γ ∈ susceptibleDistributions ∧
      saddleMigration β ∈ migrationRateMatrices ∧
      ∀ π ∈ susceptibleDistributions, ∀ Q ∈ migrationRateMatrices,
        growthRate β γ (optimalDistribution β γ) (saddleMigration β) ≤
            growthRate β γ π (saddleMigration β) ∧
          growthRate β γ (optimalDistribution β γ) (saddleMigration β) =
            growthRate β γ (optimalDistribution β γ) Q ∧
          growthRate β γ (optimalDistribution β γ) Q = minimaxRate β γ) ∧
    ((∀ i, 0 < γ i) → minimaxRate β γ < 0 →
      ⨅ π ∈ susceptibleDistributions, ⨆ Q ∈ migrationRateMatrices,
        (growthRate β γ π Q : EReal) < 0) ∧
    ∀ g : ℝ, (∀ i, γ i = g) →
      (∀ i, -minimaxRate β γ < γ i) ∧ minimaxRate β γ = (∑ j, (β j)⁻¹)⁻¹ - g := by
  have hB := sum_inv_pos hβ
  refine ⟨fun hγ => ⟨optimalDistribution_mem hβ hγ, saddleMigration_mem hβ, fun π hπ Q hQ => ?_⟩,
    fun hγ hχ => ?_, fun g hg => ?_⟩
  · rw [growthRate_optimal hβ (saddleMigration_mem hβ), growthRate_optimal hβ hQ]
    exact ⟨minimaxRate_le_growthRate hβ hπ, rfl, rfl⟩
  · -- the distribution `π̃_i ∝ γ_i / β_i`
    set S := ∑ j, γ j / β j with hS
    have hS1 : 1 < S := by
      have : (1 - S) * (∑ j, (β j)⁻¹)⁻¹ < 0 := hχ
      have hinv := inv_pos.mpr hB
      nlinarith
    have hS0 : 0 < S := by linarith
    set π' : ι → ℝ := fun i => γ i / β i * S⁻¹
    have hπ' : π' ∈ susceptibleDistributions := by
      refine ⟨fun i => mul_pos (div_pos (hγ i) (hβ i)) (inv_pos.mpr hS0), ?_⟩
      simp only [π', ← Finset.sum_mul, ← hS]
      exact mul_inv_cancel₀ hS0.ne'
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ γ Finset.univ_nonempty
    set c := S⁻¹ - 1
    have hc : c < 0 := by
      have : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ hS1
      linarith
    have hbound : ∀ Q ∈ migrationRateMatrices, growthRate β γ π' Q ≤ γ k₀ * c := by
      intro Q hQ
      obtain ⟨-, v, -, hv, hAv, -⟩ := exists_perron_growthRate (β := β) (γ := γ) (π := π') hQ
      have hv0 : v ≠ 0 := fun h => (hv (Classical.arbitrary ι)).ne' (by simp [h])
      obtain ⟨k, hk⟩ := Matrix.exists_re_le_sum_row_of_mem_spectrum (metzler_meanGenerator hQ)
        (MetaMathlibExt.Matrix.mem_spectrum_of_mulVec_eq_smul hv0 hAv)
      replace hk : growthRate β γ π' Q ≤ β k * π' k - γ k := by
        simpa [meanGenerator_apply, Finset.sum_add_distrib, hQ.2.1 k] using hk
      have hrow : β k * π' k - γ k = γ k * c := by
        simp only [π', c]
        field_simp [(hβ k).ne']
      rw [hrow] at hk
      have := hk₀ k (Finset.mem_univ k)
      nlinarith
    have hneg : γ k₀ * c < 0 := mul_neg_of_pos_of_neg (hγ k₀) hc
    calc ⨅ π ∈ susceptibleDistributions, ⨆ Q ∈ migrationRateMatrices,
          (growthRate β γ π Q : EReal)
        ≤ ⨆ Q ∈ migrationRateMatrices, (growthRate β γ π' Q : EReal) := iInf₂_le π' hπ'
      _ ≤ ((γ k₀ * c : ℝ) : EReal) :=
          iSup₂_le fun Q hQ => EReal.coe_le_coe_iff.mpr (hbound Q hQ)
      _ < 0 := by exact_mod_cast hneg
  · have hχ : minimaxRate β γ = (∑ j, (β j)⁻¹)⁻¹ - g := by
      have hsum : ∑ j, γ j / β j = g * ∑ j, (β j)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hg j, div_eq_mul_inv]
      rw [minimaxRate, hsum, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hB.ne', mul_one]
    refine ⟨fun i => ?_, hχ⟩
    rw [hχ, hg i]
    linarith [inv_pos.mpr hB]

/-! ### The growth of the expected numbers of infectives -/

-- For an irreducible migration rate matrix `Q`, the expected numbers `m t` of infectives, which
-- solve `m' = m A(π, Q)` from a nonnegative nonzero initial vector, have total growing at the rate
-- `τ(π, Q)`: `log (∑ i, m t i) / t → τ(π, Q)`.
theorem tendsto_log_sum_div_growthRate [Nonempty ι] {β γ π : ι → ℝ} {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ migrationRateMatrices) {m : ℝ → ι → ℝ}
    (hm : ∀ t, 0 ≤ t → HasDerivAt m (m t ᵥ* meanGenerator β γ π Q) t)
    (hm0 : ∀ i, 0 ≤ m 0 i) (hm0' : m 0 ≠ 0) :
    Tendsto (fun t => Real.log (∑ i, m t i) / t) atTop (𝓝 (growthRate β γ π Q)) := by
  obtain ⟨u, -, hu, -, -, huA⟩ := exists_perron_growthRate (β := β) (γ := γ) (π := π) hQ
  have hirr := (isSupportIrreducible_meanGenerator (β := β) (γ := γ) (π := π) hQ).transpose
  refine hirr.tendsto_log_sum_div (fun i j hij => metzler_meanGenerator hQ j i (Ne.symm hij)) hu
    (by rw [mulVec_transpose]; exact huA) (fun t ht => ?_) hm0 hm0'
  rw [mulVec_transpose]
  exact hm t ht

/-! ### Admission controls -/

-- Admission controls with detailed balance impose a distribution of susceptibles: if the
-- susceptibles migrate from `i` to `j ≠ i` at rate `R i j` and are admitted with probability
-- `p i j`, and `R j i p j i ν j = R i j p i j ν i` for all `i`, `j`, then `ν` is stationary for the
-- controlled rate matrix.
theorem vecMul_admission_eq_zero (R p : Matrix ι ι ℝ) {ν : ι → ℝ}
    (h : ∀ i j, R j i * p j i * ν j = R i j * p i j * ν i) :
    ν ᵥ* (fun i j => if i = j then -∑ k ∈ univ.erase i, R i k * p i k else R i j * p i j) = 0 := by
  funext j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ univ.erase j,
      ν i * (if i = j then -∑ k ∈ univ.erase i, R i k * p i k else R i j * p i j) =
        ∑ i ∈ univ.erase j, ν j * (R j i * p j i) :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp only [hne, ↓reduceIte]
      linarith [h j i]
  rw [hrest, ← Finset.mul_sum]
  simp only [↓reduceIte]
  ring

end Domains.Biology.Epidemiology.MetapopulationMinimax
