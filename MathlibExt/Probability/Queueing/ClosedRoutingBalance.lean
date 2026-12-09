/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.KolmogorovCycleNecessity
public import Mathlib.Data.Matrix.Mul

import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# Routing balance in a closed queueing network

In a closed network of `N = M + 1` stations with Markov routing, a customer served at station `i`
moves to station `j` with probability `p_{ij}`, and the routing matrix `P = (p_{ij})` is a
`StochasticMatrix M`. The closed traffic equations for the relative traffic rates are
`Λ i = ∑ j, Λ j * p_{ji}` for every station `i`, that is, `Λ P = Λ`.

## Main results

* `StochasticMatrix.closed_routing_balance`: the closed traffic equations are `Λ P = Λ`; a strictly
  positive solution, divided by its sum, is a stationary distribution of `P`; and, for an
  irreducible `P`, a strictly positive solution exists and is unique up to a positive factor.

## Implementation notes

The product `Λ P` is `Λ ᵥ* Matrix.of P.prob`. Existence and uniqueness come from the Abel means
of `MathlibExt.Probability.AbelResolvent`: every state is reached from every state, so
`existsUnique_stationary_of_reachable` gives exactly one stationary distribution and
`eq_of_vecMul_eq_self_of_reachable` identifies any two solutions of total mass `1`. Positivity
holds because a stationary `π` satisfies `π = π Pⁿ`: a state `k` with `π k > 0` reaches every `j`,
so `π j ≥ π k (Pⁿ)_{kj} > 0`. The matrix powers `StochasticMatrix.matPow` are the powers of
`Matrix.of P.prob`. No aperiodicity is assumed.

## References

* O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of
  Technology, January 5, 2017, read in the PDF on the university's web site: §7.2 (p. 52), §7.6,
  equation (7.12) and Remark 7.9 (p. 59).
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  2nd ed., American Mathematical Society (2017), read in the authors' PDF: Lemma 1.13 (p. 10),
  Corollary 1.17 and Proposition 1.19 (§1.5.4, p. 13).
-/

@[expose] public section

open Finset Matrix

namespace StochasticMatrix

variable {M : ℕ}

-- The entries of `matPow` are those of the powers of the matrix `P`.
private theorem matPow_eq_pow (P : StochasticMatrix M) (n : ℕ) (i j : Fin (M + 1)) :
    P.matPow n i j = (Matrix.of P.prob ^ n) i j := by
  induction n generalizing i j with
  | zero => simp [matPow, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [matPow, ih, Matrix.of_apply]

private theorem of_prob_mem_rowStochastic (P : StochasticMatrix M) :
    Matrix.of P.prob ∈ rowStochastic ℝ (Fin (M + 1)) :=
  mem_rowStochastic_iff_sum.2 ⟨P.nonneg, P.row_sum⟩

-- The closed traffic equations are `Λ P = Λ`.
private theorem traffic_iff_vecMul (P : StochasticMatrix M) (Λ : Fin (M + 1) → ℝ) :
    (∀ i, Λ i = ∑ j, Λ j * P.prob j i) ↔ Λ ᵥ* Matrix.of P.prob = Λ := by
  constructor
  · intro h
    funext i
    rw [h i]
    rfl
  · intro h i
    conv_lhs => rw [← h]
    rfl

-- A stationary vector is stationary for every power of `P`.
private theorem vecMul_pow_eq_self {A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    {π : Fin (M + 1) → ℝ} (h : π ᵥ* A = π) (n : ℕ) : π ᵥ* A ^ n = π := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, h]

/-- **Routing balance in a closed queueing network.** Let $P = (p_{ij})$ be a stochastic matrix on
the states $\{0, 1, \dots, M\}$, the routing matrix of a closed network of $N = M + 1$ stations,
and call a vector $\Lambda$ a solution of the closed traffic equations if
$\Lambda_i = \sum_j \Lambda_j p_{ji}$ for every station $i$. Then:

1. $\Lambda$ is a solution if and only if $\Lambda P = \Lambda$;
2. if $\Lambda$ is a strictly positive solution, then $\Lambda / \sum_j \Lambda_j$ is a stationary
   probability distribution of $P$;
3. if $P$ is irreducible, there is a strictly positive solution, and any two strictly positive
   solutions $\Lambda$, $\Lambda'$ satisfy $\Lambda' = c \Lambda$ for some $c > 0$.

Source: O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of
Technology, January 5, 2017, read in the PDF on the university's web site: §7.2 (p. 52) for Markov
routing in a closed network, §7.6, equation (7.12) (p. 59) for the closed traffic equations, and
Remark 7.9 (p. 59), which notes that they have the form $\pi = \pi P$ and determine their solutions
up to a multiplicative constant. D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society (2017), read in the
authors' PDF: Corollary 1.17 (§1.5.4, p. 13), a unique stationary distribution for an irreducible
chain, whose proof shows that the solutions of $\nu = \nu P$ form a one-dimensional space, and
Proposition 1.19 (p. 13), $\pi(z) = 1 / E_z \tau_z^+$, with $E_z \tau_z^+ < \infty$ by Lemma 1.13
(p. 10). The proof is derived here: the existence and uniqueness of the stationary distribution
come from the Abel means of the powers of $P$, and its positivity from $\pi = \pi P^n$. -/
theorem closed_routing_balance (P : StochasticMatrix M) :
    (∀ Λ : Fin (M + 1) → ℝ, (∀ i, Λ i = ∑ j, Λ j * P.prob j i) ↔ Λ ᵥ* Matrix.of P.prob = Λ) ∧
    (∀ Λ : Fin (M + 1) → ℝ, (∀ i, 0 < Λ i) → (∀ i, Λ i = ∑ j, Λ j * P.prob j i) →
      ∃ π : Distribution M, P.IsStationary π ∧ ∀ i, π.val i = Λ i / ∑ j, Λ j) ∧
    (P.IsIrreducible →
      (∃ Λ : Fin (M + 1) → ℝ, (∀ i, 0 < Λ i) ∧ ∀ i, Λ i = ∑ j, Λ j * P.prob j i) ∧
      ∀ Λ Λ' : Fin (M + 1) → ℝ, (∀ i, 0 < Λ i) → (∀ i, Λ i = ∑ j, Λ j * P.prob j i) →
        (∀ i, 0 < Λ' i) → (∀ i, Λ' i = ∑ j, Λ' j * P.prob j i) →
          ∃ c : ℝ, 0 < c ∧ Λ' = c • Λ) := by
  set A := Matrix.of P.prob with hA
  have hAP : A ∈ rowStochastic ℝ (Fin (M + 1)) := P.of_prob_mem_rowStochastic
  have hsum_pos : ∀ Λ : Fin (M + 1) → ℝ, (∀ i, 0 < Λ i) → 0 < ∑ j, Λ j := fun Λ hΛ =>
    Finset.sum_pos (fun i _ => hΛ i) Finset.univ_nonempty
  refine ⟨P.traffic_iff_vecMul, fun Λ hΛ hsol => ?_, fun hirr => ?_⟩
  · -- Normalization of a strictly positive solution.
    have hS := hsum_pos Λ hΛ
    refine ⟨⟨fun i => Λ i / ∑ j, Λ j, fun i => div_nonneg (hΛ i).le hS.le, ?_⟩, fun j => ?_,
      fun i => rfl⟩
    · rw [← Finset.sum_div, div_self hS.ne']
    · change ∑ i, Λ i / (∑ k, Λ k) * P.prob i j = Λ j / ∑ k, Λ k
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, ← hsol j]
  -- Every state reaches the state `0`.
  have hr : ∀ i, ∃ n, 0 < (A ^ n) i 0 := fun i => by
    obtain ⟨n, -, hn⟩ := hirr i 0
    exact ⟨n, by rwa [← matPow_eq_pow]⟩
  refine ⟨?_, fun Λ Λ' hΛ hsol hΛ' hsol' => ?_⟩
  · -- Existence of a strictly positive solution: the stationary distribution.
    obtain ⟨π, ⟨hπ0, hπ1, hπP⟩, -⟩ :=
      MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable hAP hr
    obtain ⟨k, hk⟩ : ∃ k, 0 < π k := by
      by_contra h
      push Not at h
      have h0 : ∑ i, π i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hπ0 i)
      rw [h0] at hπ1
      exact zero_ne_one hπ1
    refine ⟨π, fun j => ?_, (P.traffic_iff_vecMul π).2 hπP⟩
    obtain ⟨n, -, hn⟩ := hirr k j
    rw [matPow_eq_pow] at hn
    have hj : π j = ∑ i, π i * (A ^ n) i j := by
      conv_lhs => rw [← vecMul_pow_eq_self hπP n]
      rfl
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ π i * (A ^ n) i j := fun i _ =>
      mul_nonneg (hπ0 i) (by rw [← matPow_eq_pow]; exact P.matPow_nonneg n i j)
    rw [hj]
    exact lt_of_lt_of_le (mul_pos hk hn) (Finset.single_le_sum hnn (Finset.mem_univ k))
  · -- Uniqueness up to a positive factor: normalize both solutions to total mass `1`.
    have hS := hsum_pos Λ hΛ
    have hS' := hsum_pos Λ' hΛ'
    have hv : ∀ L : Fin (M + 1) → ℝ, (∀ i, L i = ∑ j, L j * P.prob j i) → 0 < ∑ j, L j →
        ((∑ j, L j)⁻¹ • L) ᵥ* A = (∑ j, L j)⁻¹ • L ∧ ∑ i, ((∑ j, L j)⁻¹ • L) i = 1 := by
      intro L hL hpos
      refine ⟨by rw [smul_vecMul, (P.traffic_iff_vecMul L).1 hL], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
    obtain ⟨h1, h2⟩ := hv Λ hsol hS
    obtain ⟨h1', h2'⟩ := hv Λ' hsol' hS'
    have heq :=
      MathlibExt.Probability.AbelResolvent.eq_of_vecMul_eq_self_of_reachable hAP hr h1 h2 h1' h2'
    refine ⟨(∑ j, Λ' j) / ∑ j, Λ j, div_pos hS' hS, ?_⟩
    funext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp at hi ⊢
    linear_combination -hi

end StochasticMatrix
