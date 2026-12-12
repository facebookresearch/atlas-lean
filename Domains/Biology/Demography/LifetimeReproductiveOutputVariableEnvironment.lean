/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.RewardMomentRecursion
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Moments of reproductive output in variable environments

An individual moves among the stages $S$ of its life cycle, and the environment among finitely
many states $E$. In environment $e$ the individual moves from stage $j$ to stage $i$ with
probability $P_e(i, j)$ and collects a reward with law $q_e(i, j)$; then the environment moves from
$e$ to $e'$ with probability $M(e', e)$. Following Caswell, the pairs (stage, environment), ordered
stage first, form one Markov chain, built with the vec-permutation matrix
$K = \sum_{i, e} E_{ie} \otimes E_{ie}^{\mathsf T}$: with the block-diagonal demographic matrix
$\mathbb P = \sum_e e_e e_e^{\mathsf T} \otimes P_e$, the environmental matrix
$\mathbb M = I_S \otimes M$ and the reward-moment blocks
$\mathbb R_k = \sum_e \mathbf 1 e_e^{\mathsf T} \otimes R_k[e]$, its transition matrix is
$\widetilde P = \mathbb M K \mathbb P K^{\mathsf T}$ and its reward-moment matrices are
$\widetilde R_k = K \mathbb R_k K^{\mathsf T}$. `variable_environment_moment_recursions` states
the entries of $\widetilde P$, that it is column-stochastic, the entries of $\widetilde R_k$, the
moment recursion for the joint chain, and the averages of its moment vectors over nonnegative
weights on the initial environment.

## Implementation notes

`K` sends a vector indexed environment first to the same vector indexed stage first, so
`K A Kᵀ` reindexes a matrix `A` with rows and columns indexed environment first. The moment
recursion for the joint chain is `RewardMomentRecursion.pathMoment_succ`. A lifetime limit for the
joint chain would need the individual to die eventually whatever the environments, which
`ρ(U[e]) < 1` for each environment does not give, so only finite horizons are treated.

## References

* H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output",
  PLoS ONE 6(6) (2011), e20809, section "Lifetime reproduction in variable environments",
  Eqs. (37)–(53).
-/

@[expose] public section

namespace Domains.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment

open MeasureTheory
open scoped BigOperators ENNReal Matrix Kronecker
open MathlibExt.Probability.MarkovChain.RewardPathLaw
open MathlibExt.Probability.MarkovChain.RewardMomentRecursion

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

-- The entries of the vec-permutation matrix.
private theorem vecPerm_apply (a : S) (b : E) (c : E) (d : S) :
    (∑ i : S, ∑ e : E, (Matrix.single i e (1 : ℝ) : Matrix S E ℝ) ⊗ₖ
      (Matrix.single i e (1 : ℝ) : Matrix S E ℝ)ᵀ) (a, b) (c, d) =
      if a = d ∧ b = c then 1 else 0 := by
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun e _ => by simp [hi])
    (by simp), Finset.sum_eq_single c (fun e _ he => by simp [he]) (by simp)]
  by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp [h1, h2, eq_comm]

-- Conjugating by the vec-permutation matrix reindexes a matrix from environment-first to
-- stage-first order.
private theorem vecPerm_mul_mul_transpose (A : Matrix (E × S) (E × S) ℝ) (x y : S × E) :
    ((∑ i : S, ∑ e : E, (Matrix.single i e (1 : ℝ) : Matrix S E ℝ) ⊗ₖ
      (Matrix.single i e (1 : ℝ) : Matrix S E ℝ)ᵀ) * A *
      (∑ i : S, ∑ e : E, (Matrix.single i e (1 : ℝ) : Matrix S E ℝ) ⊗ₖ
        (Matrix.single i e (1 : ℝ) : Matrix S E ℝ)ᵀ)ᵀ) x y = A (x.2, x.1) (y.2, y.1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vecPerm_apply, Fintype.sum_prod_type]
  simp [ite_and, Finset.sum_ite_eq]

/-- **Moment recursions in a variable environment.** Let $S$ be a finite set of stages and $E$ a
finite set of environmental states. In environment $e$ an individual moves from stage $j$ to stage
$i$ with probability $P_e(i, j)$, where each matrix $P_e$ is column-stochastic (nonnegative entries,
each column summing to $1$), and collects a reward with law $q_e(i, j)$, a probability measure on
$\mathbb R$ under which every power $r^k$ of the reward is integrable; then the environment moves
from $e$ to $e'$ with probability $M(e', e)$, where $M$ is column-stochastic. Let $R_k[e]$ be the
matrix of $k$-th reward moments in environment $e$, $R_k[e](i, j) = \int r^k \, dq_e(i, j)(r)$. With
$E_{ie}$ the $S \times E$ matrix with a $1$ in entry $(i, e)$ and zeros elsewhere, $e_e$ the unit
vector of $e$ and $\mathbf 1$ the vector of ones, both indexed by $E$, $I_S$ the identity on the
stages and $\otimes$ the Kronecker product, let

$$K = \sum_{i \in S} \sum_{e \in E} E_{ie} \otimes E_{ie}^{\mathsf T}, \qquad
  \mathbb P = \sum_{e \in E} e_e e_e^{\mathsf T} \otimes P_e, \qquad
  \mathbb M = I_S \otimes M, \qquad
  \mathbb R_k = \sum_{e \in E} \mathbf 1 e_e^{\mathsf T} \otimes R_k[e]$$

be the vec-permutation matrix, the block-diagonal demographic matrix, the environmental matrix and
the reward-moment blocks, and let $\widetilde P = \mathbb M K \mathbb P K^{\mathsf T}$ and
$\widetilde R_k = K \mathbb R_k K^{\mathsf T}$, matrices indexed by the pairs (stage, environment).
Then the entry of $\widetilde P$ for the move from $(j, e)$ to $(i, e')$ is $M(e', e) P_e(i, j)$,
$\widetilde P$ is column-stochastic, and the entry of $\widetilde R_k$ for that move is
$R_k[e](i, j)$, the $k$-th moment of $q_e(i, j)$.

On the pairs, consider the chain with transition matrix $\widetilde P$ and reward law $q_e(i, j)$
on the move from $(j, e)$ to $(i, e')$. Its finite-horizon law from a pair is the probability
measure on the pairs $x_0, \dots, x_t$ and the rewards $r_0, \dots, r_{t-1}$ of its first $t$ moves:
the point mass at the path that consists of the pair alone for $t = 0$, and for $t + 1$ the sum
over the next pair $y$ of the probability of moving to $y$ times the image of the product of the
reward law of that move and the law of horizon $t$ from $y$ under putting the pair and the first
reward in front. Let $\widetilde\rho_k(t)$ be the vector, by starting pair, of the $k$-th moments of
the total reward $r_0 + \dots + r_{t-1}$ under these laws. Then for all $k$ and $t$

$$\widetilde\rho_k(t + 1) = \sum_{j=0}^{k} \binom{k}{j}
  (\widetilde P \circ \widetilde R_{k-j})^{\mathsf T} \widetilde\rho_j(t),$$

where $\circ$ is the entrywise product. For nonnegative weights $\pi_e$ on the environments, every
$k$, $t$ and stage $i$, the entry at $i$ of $(I_S \otimes \pi^{\mathsf T}) \widetilde\rho_k(t)$
is the integral of $(r_0 + \dots + r_{t-1})^k$ against the sum over $e$ of $\pi_e$ times the
finite-horizon law from $(i, e)$; for a probability vector $\pi$, such as a stationary
distribution of $M$, that sum is the law of the first $t$ moves from stage $i$ when the initial
environment is drawn from $\pi$.

Source: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, section "Lifetime reproduction in variable environments",
Eqs. (37)–(53), which are stated there for life-cycle matrices with an absorbing death state and
reward moments of orders $1$, $2$ and $3$, with the moments of lifetime reward averaged over the
stationary distribution of the environment; Eq. (50) writes the reward-moment matrices as
$\mathbb R_j K^{\mathsf T}$. The matrices $\widetilde R_k = K \mathbb R_k K^{\mathsf T}$, the
entries of $\widetilde P$ and $\widetilde R_k$, the column sums of $\widetilde P$, and the averages
of the finite-horizon moments over nonnegative weights are derived here. -/
theorem variable_environment_moment_recursions [MeasurableSpace S] [MeasurableSpace E]
    (P : E → Matrix S S ℝ) (q : E → S → S → Measure ℝ) [∀ e i j, IsProbabilityMeasure (q e i j)]
    (hP : ∀ e, P e ∈ Matrix.colStochastic ℝ S)
    (hq : ∀ k e i j, Integrable (fun r : ℝ => r ^ k) (q e i j))
    (M : Matrix E E ℝ) (hM : M ∈ Matrix.colStochastic ℝ E) :
    let K : Matrix (S × E) (E × S) ℝ := ∑ i : S, ∑ e : E,
      (Matrix.single i e (1 : ℝ) : Matrix S E ℝ) ⊗ₖ (Matrix.single i e (1 : ℝ) : Matrix S E ℝ)ᵀ
    let PP : Matrix (E × S) (E × S) ℝ := ∑ e : E, (Matrix.single e e (1 : ℝ) : Matrix E E ℝ) ⊗ₖ P e
    let MM : Matrix (S × E) (S × E) ℝ := (1 : Matrix S S ℝ) ⊗ₖ M
    let Pt := MM * K * PP * K.transpose
    let R : E → ℕ → Matrix S S ℝ := fun e k => Matrix.of fun i j => ∫ r, r ^ k ∂q e i j
    let RR : ℕ → Matrix (E × S) (E × S) ℝ := fun k => ∑ e : E,
      (Matrix.of fun (_ e' : E) => if e' = e then (1 : ℝ) else 0) ⊗ₖ R e k
    let Rt := fun k => K * RR k * K.transpose
    let qt : S × E → S × E → Measure ℝ := fun x y => q y.2 x.1 y.1
    (∀ x y, Pt x y = M x.2 y.2 * P y.2 x.1 y.1) ∧
    Pt ∈ Matrix.colStochastic ℝ (S × E) ∧
    (∀ k, Rt k = fun x y => ∫ r, r ^ k ∂qt x y) ∧
    (∀ k t, pathMoment Pt qt k (t + 1) = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • (Pt ⊙ Rt (k - j)).transpose.mulVec (pathMoment Pt qt j t)) ∧
    (∀ π : E → ℝ, (∀ e, 0 ≤ π e) → ∀ k t i,
      ((1 : Matrix S S ℝ) ⊗ₖ Matrix.replicateRow Unit π).mulVec (pathMoment Pt qt k t) (i, ()) =
        ∫ z, (∑ u, z.2 u) ^ k ∂(∑ e, ENNReal.ofReal (π e) • pathLaw Pt qt t (i, e))) := by
  intro K PP MM Pt R RR Rt qt
  have hqt : ∀ x y, IsProbabilityMeasure (qt x y) := fun x y => by
    simp only [qt]
    infer_instance
  have hentries : ∀ x y, Pt x y = M x.2 y.2 * P y.2 x.1 y.1 := by
    intro x y
    have hB : ∀ z w, (K * PP * K.transpose) z w = PP (z.2, z.1) (w.2, w.1) := fun z w =>
      vecPerm_mul_mul_transpose PP z w
    have hPt : Pt = MM * (K * PP * K.transpose) := by
      simp only [Pt, Matrix.mul_assoc]
    rw [hPt, Matrix.mul_apply]
    simp_rw [hB]
    simp only [Fintype.sum_prod_type, MM, PP, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.single_apply]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hqint : ∀ k x y, Integrable (fun r : ℝ => r ^ k) (qt x y) := fun k x y => hq k _ _ _
  have hRt : ∀ k, Rt k = fun x y => ∫ r, r ^ k ∂qt x y := by
    intro k
    funext x y
    have h := vecPerm_mul_mul_transpose (S := S) (E := E) (RR k) x y
    simp only [Rt, K]
    rw [h]
    simp [RR, R, qt, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  refine ⟨hentries, ?_, hRt, fun k t => ?_, fun π hπ k t i => ?_⟩
  · refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun x y => ?_, fun y => ?_⟩
    · rw [hentries]
      exact mul_nonneg (hM.1 _ _) ((hP _).1 _ _)
    · have hsum : ∑ x, Pt x y = ∑ i, ∑ e', M e' y.2 * P y.2 i y.1 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e' _ => hentries (i, e') y
      rw [hsum]
      simp_rw [← Finset.sum_mul, (Matrix.mem_colStochastic_iff_sum.1 hM).2 y.2, one_mul]
      exact (Matrix.mem_colStochastic_iff_sum.1 (hP y.2)).2 y.1
  · have hPt0 : ∀ x y, 0 ≤ Pt x y := fun x y => by
      rw [hentries]
      exact mul_nonneg (hM.1 _ _) ((hP _).1 _ _)
    simp only [hRt]
    exact pathMoment_succ hPt0 hqint k t
  · have hint : ∀ e, Integrable (fun z : (Fin (t + 1) → S × E) × (Fin t → ℝ) => (∑ u, z.2 u) ^ k)
        (ENNReal.ofReal (π e) • pathLaw Pt qt t (i, e)) := fun e =>
      (integrable_pathMoment hqint t k (i, e)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun e _ => hint e]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal (hπ _), smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.replicateRow_apply]
    simp [pathMoment, ite_mul, Finset.sum_ite_eq]

end Domains.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment
