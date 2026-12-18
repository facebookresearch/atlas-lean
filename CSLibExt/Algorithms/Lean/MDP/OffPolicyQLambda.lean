/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint

/-!
# Q(λ) with off-policy corrections

For a finite Markov decision process `M : MDP S A ℝ`, a discount `γ`, a trace parameter `lam`
and two stationary stochastic policies, the target `π` and the behaviour `μ`, this file defines
the off-policy `Q^π(λ)` operator of Harutyunyan, Bellemare, Stepleton and Munos,

`R^{π,μ}_λ Q = Q + (I - λ γ P^μ)⁻¹ (T^π Q - Q)`,

where `T^π = stochQBellman M γ π` is the Q-function Bellman operator of `π` and
`P^μ = stateActionKernel M μ` is the state-action transition matrix of `μ`, and proves that it
contracts around the action value `Q^π` when `μ` is close enough to `π`.

## Main definitions

* `offPolicyQLambda`: the operator `R^{π,μ}_λ`, with Mathlib's matrix inverse, which is `0` for a
  singular matrix.

## Main results

* `isUnit_one_sub_smul_stateActionKernel`: for a stochastic `M` and `0 ≤ c < 1`, the matrix
  `I - c P^μ` is invertible; with `c = λ γ` this covers every `λ ∈ [0, 1]` and `0 ≤ γ < 1`,
  `λ γ = 0` included, so the inverse in `offPolicyQLambda` is a true inverse there.
* `offPolicyQLambda_eq_iff`: in that case, `R^{π,μ}_λ Q = Q'` if and only if
  `(I - λ γ P^μ) (Q' - Q) = T^π Q - Q`.
* `offPolicyQLambda_contraction`: for a stochastic `M`, `0 < γ < 1`, `0 < λ ≤ 1`, `ε ≥ 0`,
  `∑ a, |π(a | x) - μ(a | x)| ≤ ε` at every state and `ε < (1 - γ) / (λ γ)`, the factor
  `η = γ / (1 - λ γ) * (1 - λ + λ ε)` is less than `1`, every `Q` satisfies
  `‖R^{π,μ}_λ Q - Q^π‖ ≤ η ‖Q - Q^π‖` in the sup norm, and the iterates of `R^{π,μ}_λ` from any
  `Q` converge to `Q^π` at the rate `O(η^k)`.

## Implementation notes

The matrix `I - λ γ P^μ` is invertible when `M` is stochastic and `0 ≤ λ γ < 1`: this is the
invertibility of `I - γ P^π` in `stochQValue_unique_fixedPoint`, for the discount `λ γ` and the
policy `μ`. The Neumann series for row sums below one,
`MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one`, lives in `Domains`, which
`CSLibExt` cannot import. The proof of the contraction follows the source. Since `T^π Q^π = Q^π`,

`R^{π,μ}_λ Q - Q^π = γ (I - λ γ P^μ)⁻¹ ((1 - λ) P^π + λ (P^π - P^μ)) (Q - Q^π)`.

A row-stochastic matrix does not increase the sup norm, `‖(P^π - P^μ) u‖ ≤ ε ‖u‖`, and
`‖(I - λ γ P^μ)⁻¹ v‖ ≤ ‖v‖ / (1 - λ γ)`, since `w = (I - λ γ P^μ)⁻¹ v` satisfies
`w = v + λ γ P^μ w`. The trace parameter is written `lam`, as `λ` is reserved in Lean.

## References

* A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*,
  Algorithmic Learning Theory (ALT 2016), Lecture Notes in Computer Science 9925, Springer, 2016,
  pp. 305–320, doi:10.1007/978-3-319-46379-7_21; read in arXiv:1602.04951v2.
* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016),
  Section 2; read in arXiv:1606.02647v2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix Filter Asymptotics

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- **Q(λ) operator with off-policy corrections.** Let $M$ be a Markov decision process with
finitely many states $\mathcal{X}$ and actions $\mathcal{A}$, real rewards $r(x, a)$ and real
transition values $P(x' \mid x, a)$, let $\gamma$ and $\lambda$ be real numbers and let $\pi$ (the
target policy) and $\mu$ (the behaviour policy) be stochastic policies. For a stochastic policy
$\sigma$, let $P^\sigma$ be the matrix on state-action pairs with entries
$P^\sigma((x, a), (x', a')) = P(x' \mid x, a)\, \sigma(a' \mid x')$ and
$\mathcal{T}^\sigma Q = r + \gamma P^\sigma Q$ the Q-function Bellman operator of $\sigma$. The
off-policy $Q^\pi(\lambda)$ operator sends a Q-function $Q : \mathcal{X} \times \mathcal{A} \to
\mathbb{R}$ to

$$
\mathcal{R}^{\pi,\mu}_\lambda Q
  = Q + (I - \lambda\gamma P^\mu)^{-1}\bigl[\mathcal{T}^\pi Q - Q\bigr],
$$

where $I$ is the identity matrix and $(I - \lambda\gamma P^\mu)^{-1}$ is the inverse of the matrix
$I - \lambda\gamma P^\mu$, taken to be the zero matrix when $I - \lambda\gamma P^\mu$ is singular.

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections*, Algorithmic Learning Theory (ALT 2016), LNCS 9925, pp. 305–320; arXiv:1602.04951v2,
Section 2 (pp. 2–3), Section 3, equations (4) and (5) (p. 4), Section 4 (p. 5) and Section 5,
equation (9) (p. 7), which defines $\mathcal{R}^\pi_\lambda$ in this form. The source takes finitely
many states and actions, rewards in $[-R_{\max}, R_{\max}]$, transition probabilities, a discount
factor $\gamma$ and $\lambda \in [0, 1]$; here the transition values are any reals, $\gamma$ and
$\lambda$ any reals, and the inverse of a singular matrix is $0$.

Source claims: Harutyunyan, Bellemare, Stepleton and Munos define $\mathcal{R}^{\pi,\mu}_\lambda$ as
the $\lambda$-weighted average of the $n$-step off-policy corrected operators (Section 3,
equation (5), p. 4), and they state that it can be written as
$\mathcal{R}^{\pi,\mu}_\lambda Q(x, a) = Q(x, a) + \mathbb{E}_\mu\bigl[\sum_{t \ge 0}
(\lambda\gamma)^t \delta^\pi_t\bigr]$, where
$\delta^\pi_t = r_t + \gamma\mathbb{E}_\pi Q(x_{t+1}, \cdot) - Q(x_t, a_t)$ is the expected
temporal-difference error along a trajectory of $\mu$ (Section 4, p. 5). The source states this
without proof. Munos, Stepleton, Harutyunyan and Bellemare identify the policy-evaluation
operator $Q^\pi(\lambda)$ and the control operator $Q^*(\lambda)$ with the return-based operator
whose trace is the constant $c_s = \lambda$ (Section 2, p. 3). The source states this without
proof. -/
noncomputable def offPolicyQLambda (M : MDP S A ℝ) (γ lam : ℝ) (π μ : StochasticPolicy S A)
    (Q : S × A → ℝ) : S × A → ℝ :=
  Q + (1 - (lam * γ) • stateActionKernel M μ)⁻¹ *ᵥ (stochQBellman M γ π Q - Q)

/-- **The resolvent of the off-policy Q(λ) operator exists.** Let $M$ be a Markov decision process
with finitely many states $\mathcal{X}$ and actions $\mathcal{A}$, real rewards and transition
probabilities $P(x' \mid x, a)$ that are nonnegative and sum to $1$ over $x'$, let $\mu$ be a
stochastic policy, $P^\mu$ the matrix on state-action pairs with entries
$P^\mu((x, a), (x', a')) = P(x' \mid x, a)\, \mu(a' \mid x')$, and $c$ a real number with
$0 \le c < 1$. Then the matrix $I - c P^\mu$ is invertible. This covers $c = \lambda\gamma$ for
every $\lambda \in [0, 1]$ and $0 \le \gamma < 1$, including $\lambda\gamma = 0$, where
$I - c P^\mu = I$.

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections*, Algorithmic Learning Theory (ALT 2016), LNCS 9925, pp. 305–320; arXiv:1602.04951v2,
Section 5, equation (9) (p. 7), which uses the inverse $(I - \lambda\gamma P^\mu)^{-1}$; the source
does not state that it exists. -/
theorem isUnit_one_sub_smul_stateActionKernel {M : MDP S A ℝ} (hM : M.Stochastic) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (μ : StochasticPolicy S A) :
    IsUnit (1 - c • stateActionKernel M μ) :=
  (stochQValue_unique_fixedPoint (γ := c) hM hc0 hc1 μ).2.2.1

/-- **The off-policy Q(λ) operator solves its resolvent equation.** Let $M$ be a Markov decision
process with finitely many states $\mathcal{X}$ and actions $\mathcal{A}$, real rewards $r(x, a)$
and transition probabilities $P(x' \mid x, a)$ that are nonnegative and sum to $1$ over $x'$, let
$\gamma$ and $\lambda$ be real numbers with $0 \le \lambda\gamma < 1$ (for instance
$\lambda \in [0, 1]$ and $0 \le \gamma < 1$, including $\lambda\gamma = 0$), and let $\pi$ and
$\mu$ be stochastic policies. With $P^\mu$, $\mathcal{T}^\pi$ and
$\mathcal{R}^{\pi,\mu}_\lambda Q = Q + (I - \lambda\gamma P^\mu)^{-1}[\mathcal{T}^\pi Q - Q]$ as
for the off-policy $Q^\pi(\lambda)$ operator, for all Q-functions $Q$ and $Q'$,

$$
\mathcal{R}^{\pi,\mu}_\lambda Q = Q' \iff
  (I - \lambda\gamma P^\mu)(Q' - Q) = \mathcal{T}^\pi Q - Q.
$$

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections*, Algorithmic Learning Theory (ALT 2016), LNCS 9925, pp. 305–320; arXiv:1602.04951v2,
Section 5, equation (9) (p. 7), which defines the operator through this inverse. The source takes
finitely many states and actions, rewards in $[-R_{\max}, R_{\max}]$, a discount factor $\gamma$ and
$\lambda \in [0, 1]$; here the rewards are any reals and $\gamma$ and $\lambda$ any reals with
$0 \le \lambda\gamma < 1$. -/
theorem offPolicyQLambda_eq_iff {M : MDP S A ℝ} (hM : M.Stochastic) {γ lam : ℝ}
    (hc0 : 0 ≤ lam * γ) (hc1 : lam * γ < 1) (π μ : StochasticPolicy S A)
    (Q Q' : S × A → ℝ) :
    offPolicyQLambda M γ lam π μ Q = Q' ↔
      (1 - (lam * γ) • stateActionKernel M μ) *ᵥ (Q' - Q) = stochQBellman M γ π Q - Q := by
  have hdet := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_smul_stateActionKernel hM hc0 hc1 μ)
  constructor
  · rintro rfl
    rw [offPolicyQLambda, add_sub_cancel_left, mulVec_mulVec, mul_nonsing_inv _ hdet,
      one_mulVec]
  · intro h
    rw [offPolicyQLambda, ← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
      add_sub_cancel]

-- A row-stochastic matrix does not increase the sup norm.
private theorem norm_mulVec_le_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (v : ι → ℝ) : ‖P *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j, P i j * v j| ≤ ∑ j, |P i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * ‖v‖ := sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs (v j)).symm.le.trans
          (norm_le_pi_norm v j)) (nonneg_of_mem_rowStochastic hP)
    _ = ‖v‖ := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

-- `‖(P^π - P^μ) u‖ ≤ ε ‖u‖` when `∑ a, |π(a | x) - μ(a | x)| ≤ ε` at every state.
omit [DecidableEq S] [DecidableEq A] in
private theorem norm_kernel_sub_kernel_mulVec_le {M : MDP S A ℝ} (hM : M.Stochastic)
    {π μ : StochasticPolicy S A} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hπμ : ∀ x, ∑ a, |π.prob x a - μ.prob x a| ≤ ε) (u : S × A → ℝ) :
    ‖stateActionKernel M π *ᵥ u - stateActionKernel M μ *ᵥ u‖ ≤ ε * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε0 (norm_nonneg u))).2 fun p => ?_
  obtain ⟨x, a⟩ := p
  have hterm : ∀ x', ∑ a', M.prob x a x' * π.prob x' a' * u (x', a') -
      ∑ a', M.prob x a x' * μ.prob x' a' * u (x', a') =
        M.prob x a x' * ∑ a', (π.prob x' a' - μ.prob x' a') * u (x', a') := fun x' => by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a' _ => by ring
  rw [Pi.sub_apply, (stateActionKernel_mulVec_apply M π u x a).1,
    (stateActionKernel_mulVec_apply M μ u x a).1, ← sum_sub_distrib, Real.norm_eq_abs]
  simp_rw [hterm]
  calc |∑ x', M.prob x a x' * ∑ a', (π.prob x' a' - μ.prob x' a') * u (x', a')|
        ≤ ∑ x', M.prob x a x' * (ε * ‖u‖) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x' _ => ?_)
          rw [abs_mul, abs_of_nonneg (hM.1 x a x')]
          refine mul_le_mul_of_nonneg_left ?_ (hM.1 x a x')
          calc |∑ a', (π.prob x' a' - μ.prob x' a') * u (x', a')|
                ≤ ∑ a', |π.prob x' a' - μ.prob x' a'| * ‖u‖ := by
                  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ => ?_)
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans
                    (norm_le_pi_norm u (x', a'))) (abs_nonneg _)
            _ = (∑ a', |π.prob x' a' - μ.prob x' a'|) * ‖u‖ := (sum_mul _ _ _).symm
            _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right (hπμ x') (norm_nonneg u)
    _ = ε * ‖u‖ := by rw [← sum_mul, hM.2 x a, one_mul]

-- For a row-stochastic `P`, `0 ≤ c < 1` and an invertible `I - c P`,
-- `‖(I - c P)⁻¹ v‖ ≤ ‖v‖ / (1 - c)`: `w = (I - c P)⁻¹ v` satisfies `w = v + c P w`.
private theorem norm_inv_one_sub_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hunit : IsUnit (1 - c • P)) (v : ι → ℝ) :
    ‖(1 - c • P)⁻¹ *ᵥ v‖ ≤ ‖v‖ / (1 - c) := by
  set w := (1 - c • P)⁻¹ *ᵥ v with hw
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  have hNw : (1 - c • P) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hw' : w = v + c • (P *ᵥ w) := by
    rw [← hNw, sub_mulVec, one_mulVec, smul_mulVec]
    abel
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖w‖ ≤ ‖v‖ + c * ‖w‖ := by
    calc ‖w‖ = ‖v + c • (P *ᵥ w)‖ := by rw [← hw']
      _ ≤ ‖v‖ + ‖c • (P *ᵥ w)‖ := norm_add_le _ _
      _ = ‖v‖ + c * ‖P *ᵥ w‖ := by rw [norm_smul, Real.norm_of_nonneg hc0]
      _ ≤ ‖v‖ + c * ‖w‖ := by
        gcongr
        exact norm_mulVec_le_of_mem_rowStochastic hP w
  linarith

/-- **The off-policy Q(λ) operator contracts around the target's action value.** Let $M$ be a
Markov decision process with finitely many states $\mathcal{X}$ and actions $\mathcal{A}$, real
rewards $r(x, a)$ and transition probabilities $P(x' \mid x, a)$ that are nonnegative and sum to
$1$ over $x'$. Let $0 < \gamma < 1$, $0 < \lambda \le 1$ and $\varepsilon \ge 0$, and let $\pi$ and
$\mu$ be stochastic policies with
$\sum_{a \in \mathcal{A}} \lvert \pi(a \mid x) - \mu(a \mid x) \rvert \le \varepsilon$ at every
state $x$ and $\varepsilon < \frac{1-\gamma}{\lambda\gamma}$. Let $Q^\pi$ be the action value of
$\pi$, $\mathcal{R}^{\pi,\mu}_\lambda Q = Q + (I - \lambda\gamma P^\mu)^{-1}[\mathcal{T}^\pi Q - Q]$
the off-policy $Q^\pi(\lambda)$ operator, $\|Q\| = \max_{(x, a)} \lvert Q(x, a) \rvert$ the
supremum norm of a Q-function ($0$ when there are no pairs), and
$\eta = \frac{\gamma}{1-\lambda\gamma}\,(1 - \lambda + \lambda\varepsilon)$. Then:

1. $\eta < 1$;
2. every Q-function $Q$ satisfies
   $\|\mathcal{R}^{\pi,\mu}_\lambda Q - Q^\pi\| \le \eta\, \|Q - Q^\pi\|$;
3. for every Q-function $Q$, the iterates $Q_k = (\mathcal{R}^{\pi,\mu}_\lambda)^k Q$ satisfy
   $\|Q_k - Q^\pi\| = O(\eta^k)$ as $k \to \infty$.

Source: A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy
Corrections*, Algorithmic Learning Theory (ALT 2016), LNCS 9925, pp. 305–320; arXiv:1602.04951v2,
Section 5.1, Lemma 1 (p. 7) and its proof (pp. 7–8), whose last display, on p. 8, is item 2. The
source takes finitely many states and actions and rewards in $[-R_{\max}, R_{\max}]$, and states
the lemma for $\varepsilon < \frac{1-\gamma}{\lambda\gamma}$, which needs $\lambda\gamma > 0$.

Source claims: Munos, Stepleton, Harutyunyan and Bellemare measure how far the behaviour is from
the target by $\varepsilon = \max_x \|\pi(\cdot \mid x) - \mu(\cdot \mid x)\|_1$ and credit
Harutyunyan et al. with two results for the return-based operator with the trace $c_s = \lambda$:
for $\lambda < \frac{1-\gamma}{\gamma\varepsilon}$ it is a contraction mapping centred at $Q^\pi$,
and for $\lambda < \frac{1-\gamma}{2\gamma}$ one centred at $Q^*$, whatever the behaviour
(Section 2, p. 3). -/
theorem offPolicyQLambda_contraction {M : MDP S A ℝ} (hM : M.Stochastic) {γ lam ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hε0 : 0 ≤ ε)
    (π μ : StochasticPolicy S A) (hπμ : ∀ x, ∑ a, |π.prob x a - μ.prob x a| ≤ ε)
    (hε : ε < (1 - γ) / (lam * γ)) :
    γ / (1 - lam * γ) * (1 - lam + lam * ε) < 1 ∧
      (∀ Q : S × A → ℝ, ‖offPolicyQLambda M γ lam π μ Q -
          Function.uncurry (stochQValue hM hγ0.le hγ1 π)‖ ≤
        γ / (1 - lam * γ) * (1 - lam + lam * ε) *
          ‖Q - Function.uncurry (stochQValue hM hγ0.le hγ1 π)‖) ∧
      ∀ Q : S × A → ℝ, (fun k : ℕ => ‖(offPolicyQLambda M γ lam π μ)^[k] Q -
          Function.uncurry (stochQValue hM hγ0.le hγ1 π)‖) =O[atTop]
        fun k : ℕ => (γ / (1 - lam * γ) * (1 - lam + lam * ε)) ^ k := by
  set Qπ := Function.uncurry (stochQValue hM hγ0.le hγ1 π) with hQπ
  set P := stateActionKernel M π with hP
  set Pμ := stateActionKernel M μ with hPμ
  set η := γ / (1 - lam * γ) * (1 - lam + lam * ε) with hη
  set R := offPolicyQLambda M γ lam π μ with hR
  have hc0 : 0 ≤ lam * γ := mul_nonneg hlam0.le hγ0.le
  have hc1 : lam * γ < 1 := by nlinarith
  have hc : 0 < 1 - lam * γ := by linarith
  have hεc : ε * (lam * γ) < 1 - γ := (lt_div_iff₀ (mul_pos hlam0 hγ0)).1 hε
  have hη0 : 0 ≤ η :=
    mul_nonneg (div_nonneg hγ0.le hc.le) (by nlinarith)
  have hη1 : η < 1 := by
    rw [hη, div_mul_eq_mul_div, div_lt_one hc]
    nlinarith
  have hfix : stochQBellman M γ π Qπ = Qπ := (stochQValue_unique_fixedPoint hM hγ0.le hγ1 π).1
  have hunit : IsUnit (1 - (lam * γ) • Pμ) :=
    (stochQValue_unique_fixedPoint (γ := lam * γ) hM hc0 hc1 μ).2.2.1
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  have hPmem : P ∈ rowStochastic ℝ (S × A) := stateActionKernel_mem hM π
  have hPμmem : Pμ ∈ rowStochastic ℝ (S × A) := stateActionKernel_mem hM μ
  have hstep : ∀ Q : S × A → ℝ, ‖R Q - Qπ‖ ≤ η * ‖Q - Qπ‖ := by
    intro Q
    set d := Q - Qπ with hd
    -- `R Q - Q^π = (I - λγP^μ)⁻¹ (γ ((1 - λ) P^π d + λ (P^π d - P^μ d)))`
    have h1 : stochQBellman M γ π Q - Qπ = γ • (P *ᵥ d) := by
      conv_lhs => rw [← hfix]
      simp only [hd, stochQBellman, mulVec_sub, smul_sub]
      abel
    have hkey : R Q - Qπ = (1 - (lam * γ) • Pμ)⁻¹ *ᵥ
        (γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d))) := by
      have hdd : d = (1 - (lam * γ) • Pμ)⁻¹ *ᵥ ((1 - (lam * γ) • Pμ) *ᵥ d) := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      have hsum : stochQBellman M γ π Q - Q + (1 - (lam * γ) • Pμ) *ᵥ d =
          γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d)) := by
        calc stochQBellman M γ π Q - Q + (1 - (lam * γ) • Pμ) *ᵥ d
            = (stochQBellman M γ π Q - Qπ) - (lam * γ) • (Pμ *ᵥ d) := by
              simp only [hd, sub_mulVec, one_mulVec, smul_mulVec]
              abel
          _ = γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d)) := by
              rw [h1]
              module
      calc R Q - Qπ = (1 - (lam * γ) • Pμ)⁻¹ *ᵥ (stochQBellman M γ π Q - Q) + d := by
            simp only [hR, offPolicyQLambda, hd]
            abel
        _ = (1 - (lam * γ) • Pμ)⁻¹ *ᵥ (stochQBellman M γ π Q - Q +
              (1 - (lam * γ) • Pμ) *ᵥ d) := by
            rw [mulVec_add, ← hdd]
        _ = _ := by rw [hsum]
    -- the norm bounds
    have hPd : ‖P *ᵥ d‖ ≤ ‖d‖ := norm_mulVec_le_of_mem_rowStochastic hPmem d
    have hPPd : ‖P *ᵥ d - Pμ *ᵥ d‖ ≤ ε * ‖d‖ :=
      norm_kernel_sub_kernel_mulVec_le hM hε0 hπμ d
    have hin : ‖γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d))‖ ≤
        γ * ((1 - lam) * ‖d‖ + lam * (ε * ‖d‖)) := by
      rw [norm_smul, Real.norm_of_nonneg hγ0.le]
      gcongr
      calc ‖(1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d)‖
          ≤ ‖(1 - lam) • (P *ᵥ d)‖ + ‖lam • (P *ᵥ d - Pμ *ᵥ d)‖ := norm_add_le _ _
        _ = (1 - lam) * ‖P *ᵥ d‖ + lam * ‖P *ᵥ d - Pμ *ᵥ d‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hlam0.le]
        _ ≤ (1 - lam) * ‖d‖ + lam * (ε * ‖d‖) := by gcongr
    rw [hkey]
    calc ‖(1 - (lam * γ) • Pμ)⁻¹ *ᵥ (γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d)))‖
        ≤ ‖γ • ((1 - lam) • (P *ᵥ d) + lam • (P *ᵥ d - Pμ *ᵥ d))‖ / (1 - lam * γ) :=
          norm_inv_one_sub_mulVec_le hPμmem hc0 hc1 hunit _
      _ ≤ γ * ((1 - lam) * ‖d‖ + lam * (ε * ‖d‖)) / (1 - lam * γ) := by gcongr
      _ = η * ‖d‖ := by
          rw [hη]
          field_simp
  have hiter : ∀ Q : S × A → ℝ, ∀ k : ℕ, ‖R^[k] Q - Qπ‖ ≤ η ^ k * ‖Q - Qπ‖ := by
    intro Q k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖R (R^[k] Q) - Qπ‖ ≤ η * ‖R^[k] Q - Qπ‖ := hstep _
        _ ≤ η * (η ^ k * ‖Q - Qπ‖) := by gcongr
        _ = η * η ^ k * ‖Q - Qπ‖ := by ring
  refine ⟨hη1, hstep, fun Q => IsBigO.of_bound ‖Q - Qπ‖ (Eventually.of_forall fun k => ?_)⟩
  rw [norm_norm, Real.norm_of_nonneg (pow_nonneg hη0 k), mul_comm]
  exact hiter Q k

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
