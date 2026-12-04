/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.RecursiveLeastSquares
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.MinMax

/-!
# LSVI-UCB

LSVI-UCB (least-squares value iteration with upper confidence bounds; Jin, Yang, Wang and
Jordan) is an episodic reinforcement-learning algorithm for a known feature map
`φ : S × A → EuclideanSpace ℝ ι` (dimension `d = Fintype.card ι`). Before each episode `k` it
fits, backwards in the stage `h`, the ridge estimate `w^k_h` of the regression of the targets
`r_h(x^τ_h, a^τ_h) + max_b Q^k_{h+1}(x^τ_{h+1}, b)` on the features `φ^τ_h` of the episodes
`τ < k`, adds the elliptical bonus `β_k ‖φ‖_{(Λ^k_h)⁻¹}` and caps at the horizon `H` to get the
optimistic action values `Q^k_h`, and then acts greedily for them.

A history `ω : ℕ → ℕ → S × A` gives the state and the action `ω k h = (x^k_h, a^k_h)` of stage `h`
of episode `k`. Episodes and stages are numbered from `0`: episode `k` and stage `h` are episode
`k + 1` and step `h + 1` of the source, and stage `H` is its step `H + 1`, with `Q^k_H = 0`. The
feature map and the rewards `r : Fin H → S × A → ℝ` have the types of the linear Markov decision
processes of `CSLibExt.Algorithms.Lean.MDP.LinearMDP`; the algorithm needs no assumption on the
process.

## Main definitions

* `gramMatrix φ lam ω k h`: the Gram matrix `Λ^k_h = λ I + ∑_{τ<k} φ^τ_h (φ^τ_h)ᵀ`.
* `weight φ r lam β ω k h`: the weights `w^k_h`.
* `qValue φ r lam β ω k h`: the optimistic action values `Q^k_h`.
* `IsRun φ r lam β ω K`: `ω` is a run of LSVI-UCB for `K` episodes, its actions greedy for the
  values `Q^k_h`; `run` builds one for given initial states and transitions.
* `runT φ r lam β ω K`: LSVI-UCB in Cslib's cost monad `TimeM`, with Sherman–Morrison updates of
  the inverse Gram matrices and a memory of the feature vectors of all actions at the visited
  states, the actions taken and the rewards.

## Main results

* `sweep_spec`: in the first episode `Λ^0_h = λ I` and `w^0_h = 0`; for `λ > 0`, `Λ^k_h` is
  positive definite and `w^k_h` is the ridge estimate (`ridgeEstimate`) of the targets, the
  unique minimizer of the ridge objective (`ridge`); the values `Q^k_h` need not be linear in the
  features; they depend only on the episodes before `k`, so not on the initial state of episode
  `k`; and they depend on the history only through the stored feature vectors, actions and
  rewards.
* `runT_spec`: the exact operation count of `runT`, at most `25 d² |A| (k + 1)` for step `h` of
  episode `k` and `1 + 25 d² |A| K T` for `K` episodes (`T = KH`), whatever the states; for
  `λ > 0` the program keeps the inverse Gram matrices and chooses the greedy actions; its memory
  holds at most `3 (d² H + d |A| T)` numbers; and runs exist for all initial states and
  transitions.

## Cost model

Time is counted in `TimeM`: one unit for each addition, subtraction, multiplication, reciprocal,
square root and comparison of real numbers and for each evaluation of the feature map. Reading and
writing stored numbers, receiving states and rewards, choosing branches and loop bookkeeping are
free. Vector operations are charged their scalar operations: `2d` for a dot product (`d`
multiplications and `d` additions into a running sum), `2d²` for a product of a `d × d` matrix and
a vector, `2d` for adding a multiple of a vector to a running sum; the maximum and the greedy
choice among `|A|` computed values cost those computations and `|A| - 1` comparisons. Space is
counted as the number of stored real numbers and actions. The counts are of operations, not of
bits or wall time.

## Implementation notes

* The suprema over the actions are `⨆ b`, the maximum for a finite nonempty set of actions;
  matrix inverses and square roots follow Lean's conventions (`0` for a singular matrix or a
  negative number), which `λ > 0` makes irrelevant.
* The greedy action of a run built here (`greedy`) is the first maximizer in the list
  `Finset.univ.toList`; `IsRun` allows any maximizer.
* The Sherman–Morrison update is the matrix step `rlsStep` of recursive least squares
  (`MathlibExt.Analysis.Control.RecursiveLeastSquares`), whose iterates are the inverses of the
  Gram matrices (`rls_snd_eq_inv`). The ridge facts use `ridge`, `ridgeEstimate`, `posDef_ridge`
  and `designMatrix` (`CSLibExt.MachineLearning.Regression`).
* `TimeM` binds values of a single universe, so the program takes actions and feature indices in
  `Type`.

## References

* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
  Linear Function Approximation*, Conference on Learning Theory (COLT 2020), PMLR 125;
  arXiv:1907.05388v2, Section 2, Algorithm 1, Section 3 and the remark after Theorem 3.1.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped InnerProductSpace

universe u

namespace Cslib.MachineLearning.LSVIUCB

open Cslib.MachineLearning.LeastSquares Cslib.MachineLearning.RecursiveLeastSquares

section Sweep

variable {S : Type u} {A ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ}
variable (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
  (ω : ℕ → ℕ → S × A)

/-- **Gram matrices of LSVI-UCB.** Let $\phi : S \times A \to \mathbb{R}^\iota$ be a feature map
into the Euclidean space of a finite type $\iota$, let $\lambda \in \mathbb{R}$, and let $\omega$
be a history: $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$ is the state and the action at stage $h$
of episode $\tau$, where episodes and stages are numbered from $0$ (episode $\tau$ and stage $h$
here are episode $\tau + 1$ and step $h + 1$ of the source). The Gram matrix of stage $h$ in
episode $k$ is

$$\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h (\phi^\tau_h)^{\mathsf T},
  \qquad \phi^\tau_h = \phi(x^\tau_h, a^\tau_h).$$

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, line 4. -/
noncomputable def gramMatrix (k h : ℕ) : Matrix ι ι ℝ :=
  lam • 1 + ∑ τ ∈ range k, vecMulVec (φ (ω τ h)).ofLp (φ (ω τ h)).ofLp

/-- **Optimistic action values of LSVI-UCB.** Let $H$ be the horizon, $\phi : S \times A \to
\mathbb{R}^\iota$ a feature map into the Euclidean space of a finite type $\iota$, $r_h : S \times
A \to \mathbb{R}$ the rewards of the stages $h = 0, \dots, H - 1$, $\lambda \in \mathbb{R}$,
$(\beta_k)_{k \in \mathbb{N}}$ bonus multipliers (a constant $\beta$ is the constant sequence),
and $\omega$ a history, $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, with episodes and stages
numbered from $0$ (episode $k$ and stage $h$ here are episode $k + 1$ and step $h + 1$ of the
source, and stage $H$ is its step $H + 1$). The backward sweep of episode $k$ gives the values
$Q^k_h(x, a) = 0$ for $h \ge H$ and, for $h = H - 1, \dots, 0$,

$$Q^k_h(x, a) = \min\Big\{ (w^k_h)^{\mathsf T} \phi(x, a)
  + \beta_k \big[\phi(x, a)^{\mathsf T} (\Lambda^k_h)^{-1} \phi(x, a)\big]^{1/2},\ H \Big\},$$

$$w^k_h = (\Lambda^k_h)^{-1} \sum_{\tau < k} \phi^\tau_h
  \Big[ r_h(x^\tau_h, a^\tau_h) + \sup_{b \in A} Q^k_{h+1}(x^\tau_{h+1}, b) \Big],$$

where $\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h (\phi^\tau_h)^{\mathsf T}$ and
$\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$. Lean's conventions apply: the supremum over the
actions is their maximum when they are finitely many and at least one, and $0$ when there is
none; the inverse of a singular matrix is $0$; the square root of a negative number is $0$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, lines 3–6. -/
noncomputable def qValue (k h : ℕ) : S × A → ℝ :=
  if hh : h < H then fun xa =>
    min (((gramMatrix φ lam ω k h)⁻¹ *ᵥ ∑ τ ∈ range k,
          (r ⟨h, hh⟩ (ω τ h) + ⨆ b, qValue k (h + 1) ((ω τ (h + 1)).1, b)) • (φ (ω τ h)).ofLp) ⬝ᵥ
          (φ xa).ofLp +
        β k * √((φ xa).ofLp ⬝ᵥ ((gramMatrix φ lam ω k h)⁻¹ *ᵥ (φ xa).ofLp))) H
  else 0
termination_by H - h

-- The regression target of past episode `τ` at stage `h` of episode `k`.
noncomputable def target (k : ℕ) (h : Fin H) (τ : ℕ) : ℝ :=
  r h (ω τ h) + ⨆ b, qValue φ r lam β ω k ((h : ℕ) + 1) ((ω τ ((h : ℕ) + 1)).1, b)

/-- **Weights of LSVI-UCB.** With the notation of the optimistic action values $Q^k_h$ of
LSVI-UCB (feature map $\phi$, rewards $r_h$, $\lambda$, bonus multipliers $\beta_k$, history
$\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, episodes and stages numbered from $0$), the weights of
stage $h < H$ in episode $k$ are

$$w^k_h = (\Lambda^k_h)^{-1} \sum_{\tau < k} y^k_h(\tau) \, \phi^\tau_h, \qquad
  y^k_h(\tau) = r_h(x^\tau_h, a^\tau_h) + \sup_{b \in A} Q^k_{h+1}(x^\tau_{h+1}, b),$$

with the Gram matrix $\Lambda^k_h = \lambda I + \sum_{\tau < k} \phi^\tau_h
(\phi^\tau_h)^{\mathsf T}$, $\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$ and $Q^k_H = 0$; the inverse
of a singular matrix is $0$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, line 5. -/
noncomputable def weight (k : ℕ) (h : Fin H) : ι → ℝ :=
  (gramMatrix φ lam ω k h)⁻¹ *ᵥ ∑ τ ∈ range k, target φ r lam β ω k h τ • (φ (ω τ h)).ofLp

theorem qValue_eq (k : ℕ) (h : Fin H) (xa : S × A) :
    qValue φ r lam β ω k h xa = min (weight φ r lam β ω k h ⬝ᵥ (φ xa).ofLp +
      β k * √((φ xa).ofLp ⬝ᵥ ((gramMatrix φ lam ω k h)⁻¹ *ᵥ (φ xa).ofLp))) H := by
  rw [qValue, dite_eq_left h.2]
  rfl

theorem qValue_of_lt {k h : ℕ} (hh : h < H) (xa : S × A) :
    qValue φ r lam β ω k h xa = min (weight φ r lam β ω k ⟨h, hh⟩ ⬝ᵥ (φ xa).ofLp +
      β k * √((φ xa).ofLp ⬝ᵥ ((gramMatrix φ lam ω k h)⁻¹ *ᵥ (φ xa).ofLp))) H :=
  qValue_eq φ r lam β ω k ⟨h, hh⟩ xa

theorem qValue_of_le {k h : ℕ} (hh : H ≤ h) : qValue φ r lam β ω k h = 0 := by
  rw [qValue, dite_eq_right (not_lt.2 hh)]

/-- **Runs of LSVI-UCB.** Let $H$ be the horizon, $\phi$ a feature map into
$\mathbb{R}^\iota$, $r_h$ the rewards of the stages $h < H$, $\lambda \in \mathbb{R}$ and
$(\beta_k)_k$ bonus multipliers. A history $\omega$, $\omega(k, h) = (x^k_h, a^k_h)$ with episodes
and stages numbered from $0$, is a run of LSVI-UCB for $K$ episodes if, in every episode $k < K$
and at every stage $h < H$, the action is greedy for the optimistic action values of episode $k$:

$$Q^k_h(x^k_h, b) \le Q^k_h(x^k_h, a^k_h) \qquad \text{for every action } b,$$

where $Q^k_h$ comes from the backward sweep over the episodes $\tau < k$ of $\omega$. The
definition constrains only the actions: the initial states $x^k_0$ are arbitrary, as when an
adversary chooses them, and the next states $x^k_{h+1}$ are the ones the environment returns, in
an episodic Markov decision process draws from its transition kernel at $(x^k_h, a^k_h)$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the protocol) and
Algorithm 1, lines 1–8. -/
def IsRun (K : ℕ) : Prop :=
  ∀ k < K, ∀ h < H, ∀ b : A,
    qValue φ r lam β ω k h ((ω k h).1, b) ≤ qValue φ r lam β ω k h (ω k h)

omit [Fintype ι] in
theorem gramMatrix_zero (h : ℕ) : gramMatrix φ lam ω 0 h = lam • 1 := by
  simp [gramMatrix]

theorem weight_zero (h : Fin H) : weight φ r lam β ω 0 h = 0 := by
  simp [weight]

omit [Fintype ι] in
theorem gramMatrix_eq (k h : ℕ) :
    gramMatrix φ lam ω k h = (designMatrix (fun τ => (φ (ω τ h)).ofLp) k)ᵀ *
      designMatrix (fun τ => (φ (ω τ h)).ofLp) k + lam • 1 := by
  rw [designMatrix_transpose_mul, gramMatrix, add_comm]

omit [Fintype ι] in
theorem gramMatrix_posDef [Finite ι] {lam : ℝ} (hlam : 0 < lam) (k h : ℕ) :
    (gramMatrix φ lam ω k h).PosDef := by
  have := Fintype.ofFinite ι
  rw [gramMatrix_eq]
  exact posDef_ridge _ hlam

theorem weight_eq_ridgeEstimate (k : ℕ) (h : Fin H) :
    weight φ r lam β ω k h = ridgeEstimate (designMatrix (fun τ => (φ (ω τ h)).ofLp) k)
      (fun τ : Fin k => target φ r lam β ω k h τ) lam := by
  have hy := designMatrix_transpose_mulVec (fun τ => (φ (ω τ h)).ofLp)
    (fun j => target φ r lam β ω k h (j - 1)) k
  simp only [Nat.add_sub_cancel] at hy
  rw [weight, ridgeEstimate, ← gramMatrix_eq, hy]

omit [DecidableEq ι] in
theorem ridge_eq_sum (k h : ℕ) (y : ℕ → ℝ) (w : ι → ℝ) :
    ridge (designMatrix (fun τ => (φ (ω τ h)).ofLp) k) (fun τ : Fin k => y τ) lam w =
      ∑ τ ∈ range k, (y τ - w ⬝ᵥ (φ (ω τ h)).ofLp) ^ 2 + lam * (w ⬝ᵥ w) := by
  rw [ridge, rss_eq_sum, ← Fin.sum_univ_eq_sum_range (fun τ => (y τ - w ⬝ᵥ (φ (ω τ h)).ofLp) ^ 2)]
  congr 2
  funext τ
  simp [designMatrix, mulVec, dotProduct_comm]

-- The values of the sweep of episode `k` depend on the history only through the features of the
-- actions at the states of the episodes before `k`, the actions taken there and the rewards
-- received, and on the pair `(x, a)` only through its feature vector.
theorem qValue_congr_features {S' : Type*} {φ' : S' × A → EuclideanSpace ℝ ι}
    {r' : Fin H → S' × A → ℝ} {ω' : ℕ → ℕ → S' × A} {k : ℕ}
    (hφ : ∀ τ < k, ∀ h < H, ∀ b, φ' ((ω' τ h).1, b) = φ ((ω τ h).1, b))
    (ha : ∀ τ < k, ∀ h < H, (ω' τ h).2 = (ω τ h).2)
    (hr : ∀ τ < k, ∀ h : Fin H, r' h (ω' τ h) = r h (ω τ h)) (h : ℕ) {xa : S × A}
    {xa' : S' × A} (hxa : φ' xa' = φ xa) :
    qValue φ' r' lam β ω' k h xa' = qValue φ r lam β ω k h xa := by
  by_cases hh : h < H
  · obtain ⟨j, rfl⟩ : ∃ j : Fin H, (j : ℕ) = h := ⟨⟨h, hh⟩, rfl⟩
    have hfeat : ∀ τ ∈ range k, φ' (ω' τ j) = φ (ω τ j) := fun τ hτ =>
      calc φ' (ω' τ j) = φ' ((ω' τ j).1, (ω' τ j).2) := rfl
        _ = φ ((ω τ j).1, (ω' τ j).2) := hφ τ (mem_range.1 hτ) j hh _
        _ = φ (ω τ j) := by rw [ha τ (mem_range.1 hτ) j hh]
    have hg : gramMatrix φ' lam ω' k j = gramMatrix φ lam ω k j := by
      unfold gramMatrix
      exact congrArg _ (sum_congr rfl fun τ hτ => by rw [hfeat τ hτ])
    have ht : ∀ τ ∈ range k, target φ' r' lam β ω' k j τ = target φ r lam β ω k j τ :=
      fun τ hτ => by
        unfold target
        rw [hr τ (mem_range.1 hτ) j]
        congr 1
        by_cases hh' : (j : ℕ) + 1 < H
        · exact congrArg _ (funext fun b =>
            qValue_congr_features hφ ha hr ((j : ℕ) + 1) (hφ τ (mem_range.1 hτ) _ hh' b))
        · simp [qValue_of_le _ _ _ _ _ (not_lt.1 hh')]
    have hw : weight φ' r' lam β ω' k j = weight φ r lam β ω k j := by
      unfold weight
      rw [hg]
      exact congrArg _ (sum_congr rfl fun τ hτ => by rw [ht τ hτ, hfeat τ hτ])
    rw [qValue_eq, qValue_eq, hw, hxa, hg]
  · rw [qValue_of_le _ _ _ _ _ (not_lt.1 hh), qValue_of_le _ _ _ _ _ (not_lt.1 hh)]
    rfl
termination_by H - h

-- The values of the sweep of episode `k` depend only on the episodes before `k`.
theorem qValue_congr_past {ω' : ℕ → ℕ → S × A} {k : ℕ} (hω : ∀ τ < k, ω' τ = ω τ) (h : ℕ) :
    qValue φ r lam β ω' k h = qValue φ r lam β ω k h :=
  funext fun _ => qValue_congr_features φ r lam β ω
    (fun τ hτ h _ b => by rw [hω τ hτ]) (fun τ hτ h _ => by rw [hω τ hτ])
    (fun τ hτ h => by rw [hω τ hτ]) h rfl

-- `(λ I)⁻¹ = λ⁻¹ I`.
private theorem inv_smul_one {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix ι ι ℝ))⁻¹ = lam⁻¹ • 1 := by
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hlam, one_smul]

theorem qValue_zero_not_linear {lam : ℝ} (hlam : 0 < lam) (hβ : 0 < β 0) (h : Fin H)
    {xa₁ xa₂ : S × A} (h₁ : φ xa₁ ≠ 0) (h₂ : φ xa₂ = -φ xa₁) :
    ¬ ∃ θ : EuclideanSpace ℝ ι, ∀ xa, qValue φ r lam β ω 0 h xa = ⟪φ xa, θ⟫_ℝ := by
  rintro ⟨θ, hθ⟩
  set v := (φ xa₁).ofLp
  have hv : v ≠ 0 := fun h0 => h₁ (by simpa [v] using congrArg (WithLp.toLp 2) h0)
  have hq : ∀ xa, qValue φ r lam β ω 0 h xa =
      min (β 0 * √(lam⁻¹ * ((φ xa).ofLp ⬝ᵥ (φ xa).ofLp))) H := fun xa => by
    rw [qValue_eq, weight_zero, gramMatrix_zero, inv_smul_one hlam.ne', zero_dotProduct, zero_add,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < qValue φ r lam β ω 0 h xa₁ := by
    rw [hq]
    have hvv : 0 < v ⬝ᵥ v := by
      simpa using dotProduct_star_self_pos_iff.2 hv
    have hH : (0 : ℝ) < H := by exact_mod_cast h.pos
    exact lt_min (mul_pos hβ (Real.sqrt_pos.2 (mul_pos (inv_pos.2 hlam) hvv))) hH
  have heq : qValue φ r lam β ω 0 h xa₂ = qValue φ r lam β ω 0 h xa₁ := by
    rw [hq, hq, h₂]
    simp
  have hlin := hθ xa₂
  rw [heq, h₂, inner_neg_left, ← hθ xa₁] at hlin
  linarith

/-- **Ridge estimates and optimistic values in the sweep of LSVI-UCB.** Let $\phi$ be a feature map
from $S \times A$ into the Euclidean space $\mathbb{R}^\iota$ of a finite type $\iota$, let
$r_h$ ($h < H$) be rewards, $\lambda \in \mathbb{R}$, $(\beta_k)_k$ bonus multipliers and
$\omega$ a history, $\omega(\tau, h) = (x^\tau_h, a^\tau_h)$, and let $\Lambda^k_h$,
$w^k_h$ and $Q^k_h$ be the Gram matrices, the weights and the optimistic action values of
LSVI-UCB, with $\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$ and the regression targets
$y^k_h(\tau) = r_h(x^\tau_h, a^\tau_h) + \sup_{b} Q^k_{h+1}(x^\tau_{h+1}, b)$. Episodes and
stages are numbered from $0$.

1. In the first episode the sums are empty: $\Lambda^0_h = \lambda I$ and $w^0_h = 0$ for every
   stage $h < H$.
2. Let $\lambda > 0$, and let $X$ be the matrix with the rows $(\phi^\tau_h)^{\mathsf T}$,
   $\tau < k$. Then $\Lambda^k_h = X^{\mathsf T} X + \lambda I$ is positive definite, and $w^k_h$ is
   the ridge estimate $(X^{\mathsf T} X + \lambda I)^{-1} X^{\mathsf T} y$ for the responses
   $y_\tau = y^k_h(\tau)$: it is the unique minimizer over $w \in \mathbb{R}^\iota$ of the ridge
   objective $\sum_{\tau < k} (y^k_h(\tau) - w^{\mathsf T} \phi^\tau_h)^2 + \lambda \lVert w
   \rVert_2^2$.
3. The optimistic action values need not be linear in the features: if $\lambda > 0$,
   $\beta_0 > 0$, $h < H$ and $\phi(x', a') = -\phi(x, a) \ne 0$ for two pairs, then no
   $\theta \in \mathbb{R}^\iota$ has $Q^0_h(z) = \langle \phi(z), \theta \rangle$ for all pairs $z$.
4. The values $Q^k$ of episode $k$ depend only on the episodes before $k$: two histories that
   agree on every episode $\tau < k$ give the same $Q^k$. In particular they do not depend on the
   initial state $x^k_0$ of episode $k$, which the source receives before the sweep.
5. They depend on the history only through the feature vectors $\phi(x^\tau_h, b)$ of all actions
   $b$ at the states of the stages $h < H$ of the episodes $\tau < k$, the actions $a^\tau_h$ taken
   there and the rewards $r_h(x^\tau_h, a^\tau_h)$, and on the pair $z$ only through $\phi(z)$:
   for another history $\omega'$ on a state space $S'$, with features $\phi'$ and rewards $r'$, that
   agrees with $\omega$ on these, $Q'^k_h(z') = Q^k_h(z)$ whenever $\phi'(z') = \phi(z)$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1 and the discussion of
Section 3 (for $k = 1$, $\Lambda_h \leftarrow \lambda I$ and $w_h \leftarrow 0$; the update of
$w_h$ solves the regularized least-squares problem), and the remark after Theorem 3.1 on the data
the algorithm stores. -/
theorem sweep_spec :
    (∀ h : Fin H, gramMatrix φ lam ω 0 h = lam • 1 ∧ weight φ r lam β ω 0 h = 0) ∧
    (0 < lam → ∀ (k : ℕ) (h : Fin H),
      let X := designMatrix (fun τ => (φ (ω τ h)).ofLp) k
      let y := fun τ : Fin k => target φ r lam β ω k h τ
      gramMatrix φ lam ω k h = Xᵀ * X + lam • 1 ∧ (gramMatrix φ lam ω k h).PosDef ∧
      weight φ r lam β ω k h = ridgeEstimate X y lam ∧
      (∀ w, ridge X y lam w =
        ∑ τ ∈ range k, (target φ r lam β ω k h τ - w ⬝ᵥ (φ (ω τ h)).ofLp) ^ 2 + lam * (w ⬝ᵥ w)) ∧
      (∀ w, ridge X y lam (weight φ r lam β ω k h) ≤ ridge X y lam w) ∧
      ∀ w, ridge X y lam w ≤ ridge X y lam (weight φ r lam β ω k h) →
        w = weight φ r lam β ω k h) ∧
    (0 < lam → 0 < β 0 → ∀ (h : Fin H) (z z' : S × A), φ z ≠ 0 → φ z' = -φ z →
      ¬ ∃ θ : EuclideanSpace ℝ ι, ∀ z'', qValue φ r lam β ω 0 h z'' = ⟪φ z'', θ⟫_ℝ) ∧
    (∀ (k : ℕ) (ω' : ℕ → ℕ → S × A), (∀ τ < k, ω' τ = ω τ) →
      qValue φ r lam β ω' k = qValue φ r lam β ω k) ∧
    ∀ (S' : Type u) (φ' : S' × A → EuclideanSpace ℝ ι) (r' : Fin H → S' × A → ℝ)
      (ω' : ℕ → ℕ → S' × A) (k : ℕ),
      (∀ τ < k, ∀ h < H, ∀ b, φ' ((ω' τ h).1, b) = φ ((ω τ h).1, b)) →
      (∀ τ < k, ∀ h < H, (ω' τ h).2 = (ω τ h).2) →
      (∀ τ < k, ∀ h : Fin H, r' h (ω' τ h) = r h (ω τ h)) →
      ∀ (h : ℕ) (z : S × A) (z' : S' × A), φ' z' = φ z →
        qValue φ' r' lam β ω' k h z' = qValue φ r lam β ω k h z := by
  refine ⟨fun h => ⟨gramMatrix_zero φ lam ω h, weight_zero φ r lam β ω h⟩, fun hlam k h => ?_,
    fun hlam hβ h z z' hz hz' => qValue_zero_not_linear φ r β ω hlam hβ h hz hz',
    fun k ω' hω => funext fun h => qValue_congr_past φ r lam β ω hω h,
    fun S' φ' r' ω' k hφ ha hr h z z' hzz' =>
      qValue_congr_features φ r lam β ω hφ ha hr h hzz'⟩
  intro X y
  have hw := weight_eq_ridgeEstimate φ r lam β ω k h
  refine ⟨gramMatrix_eq φ lam ω k h, gramMatrix_posDef φ ω hlam k h, hw,
    fun w => ridge_eq_sum φ lam ω k h _ w, fun w => hw ▸ ridge_le_ridgeEstimate X y hlam w,
    fun w hle => hw ▸ eq_ridgeEstimate_of_ridge_le X y hlam (hw ▸ hle)⟩

end Sweep

/-! ### Runs -/

section Run

variable {S A ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ} [Fintype A] [Nonempty A]

-- The first maximizer of `f` in a fixed enumeration of the actions (the list
-- `Finset.univ.toList`).
noncomputable def greedy (f : A → ℝ) : A :=
  ((Finset.univ : Finset A).toList.argmax f).getD (Classical.arbitrary A)

theorem le_greedy (f : A → ℝ) (b : A) : f b ≤ f (greedy f) := by
  obtain ⟨m, hm⟩ : ∃ m, (Finset.univ : Finset A).toList.argmax f = some m := by
    refine Option.ne_none_iff_exists'.1 ?_
    rw [Ne, List.argmax_eq_none, Finset.toList_eq_nil]
    exact Finset.univ_nonempty.ne_empty
  rw [greedy, hm, Option.getD_some]
  exact List.le_of_mem_argmax (Finset.mem_toList.2 (Finset.mem_univ b)) hm

variable (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
  (init : ℕ → S) (env : ℕ → ℕ → S × A → S)

-- The states of episode `k` when every action is greedy for the action values `Q`: the episode
-- starts in `init k`, and after the action `a` in the state `x` at stage `h` it moves to
-- `env k h (x, a)`.
noncomputable def episodeState (Q : ℕ → S × A → ℝ) (k : ℕ) : ℕ → S
  | 0 => init k
  | h + 1 => env k h (episodeState Q k h, greedy fun b => Q h (episodeState Q k h, b))

-- The run of LSVI-UCB in the environment `(init, env)`: episode `k` acts greedily for the values
-- that the sweep computes from the episodes before `k`.
noncomputable def run (k : ℕ) : ℕ → S × A :=
  fun h => (episodeState init env (qValue φ r lam β (fun τ => if _hτ : τ < k then run τ else
      fun _ => (init τ, Classical.arbitrary A)) k) k h,
    greedy fun b => qValue φ r lam β (fun τ => if _hτ : τ < k then run τ else
      fun _ => (init τ, Classical.arbitrary A)) k h
      (episodeState init env (qValue φ r lam β (fun τ => if _hτ : τ < k then run τ else
        fun _ => (init τ, Classical.arbitrary A)) k) k h, b))
termination_by k

theorem run_eq (k h : ℕ) : run φ r lam β init env k h =
    (episodeState init env (qValue φ r lam β (run φ r lam β init env) k) k h,
      greedy fun b => qValue φ r lam β (run φ r lam β init env) k h
        (episodeState init env (qValue φ r lam β (run φ r lam β init env) k) k h, b)) := by
  have hq : qValue φ r lam β (fun τ => if hτ : τ < k then run φ r lam β init env τ else
      fun _ => (init τ, Classical.arbitrary A)) k = qValue φ r lam β (run φ r lam β init env) k :=
    funext fun h => qValue_congr_past φ r lam β _ (fun τ hτ => by simp [hτ]) h
  rw [run, hq]

theorem run_init (k : ℕ) : (run φ r lam β init env k 0).1 = init k := by
  rw [run_eq]
  rfl

theorem run_succ (k h : ℕ) :
    (run φ r lam β init env k (h + 1)).1 = env k h (run φ r lam β init env k h) := by
  rw [run_eq, run_eq]
  rfl

theorem isRun_run (K : ℕ) : IsRun φ r lam β (run φ r lam β init env) K := by
  intro k _ h _ b
  rw [run_eq]
  exact le_greedy (fun b => qValue φ r lam β (run φ r lam β init env) k h
    (episodeState init env (qValue φ r lam β (run φ r lam β init env) k) k h, b)) b

end Run

/-! ### Operation counts -/

section Cost

open Cslib.Algorithms.Lean MathlibExt.Analysis.Control.RecursiveLeastSquares

-- `TimeM` binds values of one universe, so the actions and the feature indices are types of
-- `Type` here.
variable {S : Type*} {A ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ}

-- The memory of the program: `feat τ h b` is the feature vector of the action `b` at the state of
-- stage `h` of episode `τ`, `act τ h` the action taken there, `rew τ h` the reward received, and
-- `inv h` the current inverse Gram matrix of stage `h`.
structure Store (A ι : Type) where
  feat : ℕ → ℕ → A → ι → ℝ
  act : ℕ → ℕ → A
  rew : ℕ → ℕ → ℝ
  inv : ℕ → Matrix ι ι ℝ

-- The dot product of two vectors of length `d`: `d` multiplications and `d` additions.
noncomputable def dotT (u v : ι → ℝ) : TimeM ℕ ℝ := ⟨u ⬝ᵥ v, 2 * Fintype.card ι⟩

-- A matrix-vector product: one dot product per row.
noncomputable def mulVecT (M : Matrix ι ι ℝ) (v : ι → ℝ) : TimeM ℕ (ι → ℝ) :=
  ⟨M *ᵥ v, 2 * Fintype.card ι ^ 2⟩

-- A vector-matrix product: one dot product per column.
noncomputable def vecMulT (v : ι → ℝ) (M : Matrix ι ι ℝ) : TimeM ℕ (ι → ℝ) :=
  ⟨v ᵥ* M, 2 * Fintype.card ι ^ 2⟩

-- `∑_{τ<k} y_τ v_τ`, computing each coefficient `y_τ` and adding `y_τ v_τ` to the running sum
-- (`d` multiplications and `d` additions).
noncomputable def sumT (k : ℕ) (y : ℕ → TimeM ℕ ℝ) (v : ℕ → ι → ℝ) : TimeM ℕ (ι → ℝ) :=
  ⟨∑ τ ∈ range k, (y τ).ret • v τ, ∑ τ ∈ range k, ((y τ).time + 2 * Fintype.card ι)⟩

-- Running one computation at each of the stages `0, …, H - 1`.
noncomputable def stagesT {X : Type*} (H : ℕ) (f : ℕ → TimeM ℕ X) : TimeM ℕ (ℕ → X) :=
  ⟨fun h => (f h).ret, ∑ h ∈ range H, (f h).time⟩

-- The value `min (wᵀ v + c (vᵀ M v)^{1/2}, H)` at the feature vector `v`: two dot products, a
-- matrix-vector product, a square root, a multiplication, an addition and a minimum.
noncomputable def evalT (c : ℝ) (H : ℕ) (w : ι → ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    TimeM ℕ ℝ := do
  let s ← dotT w v
  let u ← mulVecT M v
  let q ← dotT v u
  TimeM.tick 4
  pure (min (s + c * √q) H)

-- The Sherman–Morrison update `M - (M v)(vᵀ M) / (1 + vᵀ M v)` of the inverse `M` of a matrix
-- after adding `v vᵀ` to it: the products `M v` and `vᵀ M`, the dot product `vᵀ (M v)`, the sum
-- `1 + vᵀ M v` and its reciprocal, `d` multiplications scaling `M v`, `d²` multiplications for the
-- outer product and `d²` subtractions.
noncomputable def updateT (M : Matrix ι ι ℝ) (v : ι → ℝ) : TimeM ℕ (Matrix ι ι ℝ) := do
  let u ← mulVecT M v
  let u' ← vecMulT v M
  let q ← dotT v u
  TimeM.tick (2 + Fintype.card ι + 2 * Fintype.card ι ^ 2)
  pure (M - vecMulVec ((1 + q)⁻¹ • u) u')

-- The cost of one evaluation of an optimistic value.
def evalCost (d : ℕ) : ℕ := 2 * d ^ 2 + 4 * d + 4

-- The cost of one Sherman–Morrison update.
def updateCost (d : ℕ) : ℕ := 6 * d ^ 2 + 3 * d + 2

omit [DecidableEq ι] in
theorem evalT_ret (c : ℝ) (H : ℕ) (w : ι → ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (evalT c H w M v).ret = min (w ⬝ᵥ v + c * √(v ⬝ᵥ (M *ᵥ v))) H := rfl

omit [DecidableEq ι] in
theorem evalT_time (c : ℝ) (H : ℕ) (w : ι → ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (evalT c H w M v).time = evalCost (Fintype.card ι) := by
  simp only [evalT, dotT, mulVecT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, evalCost]
  ring

omit [DecidableEq ι] in
theorem updateT_time (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (updateT M v).time = updateCost (Fintype.card ι) := by
  simp only [updateT, dotT, mulVecT, vecMulT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    updateCost]
  ring

omit [DecidableEq ι] in
-- The update is the matrix step of recursive least squares.
theorem updateT_ret (M : Matrix ι ι ℝ) (v : ι → ℝ) (y : ℝ) (θ : ι → ℝ) :
    (updateT M v).ret = (rlsStep v y (θ, M)).2 := by
  simp only [updateT, dotT, mulVecT, vecMulT, TimeM.ret_bind, TimeM.ret_pure, rlsStep]
  rw [Matrix.mul_vecMulVec, vecMulVec_mul, smul_vecMulVec]

variable [Fintype A] [Nonempty A]

-- Computing the feature vectors of the `|A|` actions at a state: one evaluation of the feature map
-- each.
noncomputable def featuresT (φ : S × A → EuclideanSpace ℝ ι) (s : S) : TimeM ℕ (A → ι → ℝ) :=
  ⟨fun b => (φ (s, b)).ofLp, Fintype.card A⟩

-- The maximum over the actions of computed values: the `|A|` computations and `|A| - 1`
-- comparisons.
noncomputable def maxT (f : A → TimeM ℕ ℝ) : TimeM ℕ ℝ :=
  ⟨⨆ b, (f b).ret, ∑ b, (f b).time + (Fintype.card A - 1)⟩

-- The greedy action for computed values: the `|A|` computations and `|A| - 1` comparisons.
noncomputable def argmaxT (f : A → TimeM ℕ ℝ) : TimeM ℕ A :=
  ⟨greedy fun b => (f b).ret, ∑ b, (f b).time + (Fintype.card A - 1)⟩

-- The regression target of past episode `τ` at stage `h`, from the stored rewards and features
-- and the weights `wn` of stage `h + 1`; the values of stage `H` are `0`.
noncomputable def targetT (st : Store A ι) (c : ℝ) (H h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    TimeM ℕ ℝ := do
  let m ← if h + 1 < H then maxT fun b => evalT c H wn (st.inv (h + 1)) (st.feat τ (h + 1) b)
    else pure 0
  TimeM.tick 1
  pure (st.rew τ h + m)

-- Stage `h` of the backward sweep of episode `k`: the weights `M ∑_{τ<k} y_τ φ^τ_h`.
noncomputable def stageT (st : Store A ι) (c : ℝ) (H k h : ℕ) (wn : ι → ℝ) :
    TimeM ℕ (ι → ℝ) := do
  let b ← sumT k (targetT st c H h wn) fun τ => st.feat τ h (st.act τ h)
  mulVecT (st.inv h) b

-- The backward sweep from stage `h`: the weights of the stages `h, …, H - 1`.
noncomputable def sweepT (st : Store A ι) (c : ℝ) (H k h : ℕ) : TimeM ℕ (ℕ → ι → ℝ) :=
  if hh : h < H then do
    let wts ← sweepT st c H k (h + 1)
    let w ← stageT st c H k h (wts (h + 1))
    pure (Function.update wts h w)
  else pure fun _ => 0
termination_by H - h

-- Step `h` of episode `k` after the sweep: the features of the actions at the current state, the
-- greedy action, and the Sherman–Morrison update of the inverse Gram matrix of stage `h` with the
-- feature vector of the action taken.
noncomputable def stepT (φ : S × A → EuclideanSpace ℝ ι) (ω : ℕ → ℕ → S × A) (st : Store A ι)
    (c : ℝ) (H k : ℕ) (wts : ℕ → ι → ℝ) (h : ℕ) :
    TimeM ℕ ((A → ι → ℝ) × A × Matrix ι ι ℝ) := do
  let f ← featuresT φ (ω k h).1
  let a ← argmaxT fun b => evalT c H (wts h) (st.inv h) (f b)
  let M ← updateT (st.inv h) (f (ω k h).2)
  pure (f, a, M)

-- Episode `k`: the backward sweep, then the steps `0, …, H - 1`; the memory records the features,
-- the actions taken, the rewards and the updated inverses.
noncomputable def episodeT (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (st : Store A ι) (k : ℕ) : TimeM ℕ (Store A ι × (ℕ → A)) := do
  let wts ← sweepT st (β k) H k 0
  let out ← stagesT H (stepT φ ω st (β k) H k wts)
  pure (⟨Function.update st.feat k fun h => (out h).1,
      Function.update st.act k fun h => (ω k h).2,
      Function.update st.rew k fun h => if hh : h < H then r ⟨h, hh⟩ (ω k h) else 0,
      fun h => if h < H then (out h).2.2 else st.inv h⟩, fun h => (out h).2.1)

/-- **LSVI-UCB with operation counts.** LSVI-UCB as a computation in Cslib's cost monad
`TimeM`, run on a history $\omega(k, h) = (x^k_h, a^k_h)$ for $K$ episodes, with feature map
$\phi$, rewards $r_h$, $\lambda$ and bonus multipliers $\beta_k$. It charges one unit for each
addition, subtraction, multiplication, reciprocal, square root and comparison of real numbers and
for each evaluation of $\phi$, and $2d$ for a dot product of vectors of length $d = |\iota|$ and
$2d^2$ for a product of a $d \times d$ matrix with a vector; reading and writing stored numbers,
receiving states and rewards, and bookkeeping are free. It starts with $M_h = \lambda^{-1} I$ for
every stage $h$ (one reciprocal). In episode $k$:

1. for $h = H - 1, \dots, 0$ it computes the weights
   $w_h = M_h \sum_{\tau < k} y_\tau \phi(x^\tau_h, a^\tau_h)$ from the stored data, with
   $y_\tau = r_h(x^\tau_h, a^\tau_h) + \max_b q_{h+1}(\phi(x^\tau_{h+1}, b))$ for $h < H - 1$
   and $y_\tau = r_h(x^\tau_h, a^\tau_h)$ for $h = H - 1$, where
   $q_h(v) = \min\{w_h^{\mathsf T} v + \beta_k (v^{\mathsf T} M_h v)^{1/2}, H\}$;
2. at each stage $h < H$ it evaluates $\phi$ at the actions at $x^k_h$, chooses the greedy action
   for $q_h$ (the first maximizer in a fixed enumeration of the actions), stores the feature
   vectors, the action $a^k_h$ taken and the reward $r_h(x^k_h, a^k_h)$, and replaces $M_h$ by the
   Sherman–Morrison update $M_h - (M_h v)(v^{\mathsf T} M_h) / (1 + v^{\mathsf T} M_h v)$ with
   $v = \phi(x^k_h, a^k_h)$.

It returns its memory and the actions it chose. The states and the actions taken are read from
$\omega$, as the environment reveals them.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1 and the remark after
Theorem 3.1 (storage and the Sherman–Morrison formula). -/
noncomputable def runT (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ)
    (β : ℕ → ℝ) (ω : ℕ → ℕ → S × A) : ℕ → TimeM ℕ (Store A ι × (ℕ → ℕ → A))
  | 0 => do
      TimeM.tick 1
      pure (⟨fun _ _ _ => 0, fun _ _ => Classical.arbitrary A, fun _ _ => 0,
        fun _ => lam⁻¹ • 1⟩, fun _ _ => Classical.arbitrary A)
  | K + 1 => do
      let p ← runT φ r lam β ω K
      let q ← episodeT φ r β ω p.1 K
      pure (q.1, Function.update p.2 K q.2)

-- The cost of a regression target at stage `h`.
def targetCost (d n H h : ℕ) : ℕ := (if h + 1 < H then n * evalCost d + (n - 1) else 0) + 1

-- The cost of step `h` of episode `k`: stage `h` of the sweep and the work after it.
def stepCost (d n H k h : ℕ) : ℕ :=
  k * (targetCost d n H h + 2 * d) + 2 * d ^ 2 + (n + n * evalCost d + (n - 1) + updateCost d)

omit [DecidableEq ι] [Nonempty A] in
theorem targetT_ret (st : Store A ι) (c : ℝ) (H h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    (targetT st c H h wn τ).ret = st.rew τ h + if h + 1 < H then
      ⨆ b, (evalT c H wn (st.inv (h + 1)) (st.feat τ (h + 1) b)).ret else 0 := by
  unfold targetT
  split_ifs <;> rfl

omit [DecidableEq ι] [Nonempty A] in
theorem targetT_time (st : Store A ι) (c : ℝ) (H h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    (targetT st c H h wn τ).time = targetCost (Fintype.card ι) (Fintype.card A) H h := by
  unfold targetT targetCost
  split_ifs <;>
    simp [maxT, evalT_time, TimeM.time_bind, TimeM.time_tick, sum_const, card_univ]

omit [DecidableEq ι] [Nonempty A] in
theorem stageT_time (st : Store A ι) (c : ℝ) (H k h : ℕ) (wn : ι → ℝ) :
    (stageT st c H k h wn).time = k * (targetCost (Fintype.card ι) (Fintype.card A) H h +
      2 * Fintype.card ι) + 2 * Fintype.card ι ^ 2 := by
  simp [stageT, sumT, mulVecT, targetT_time, TimeM.time_bind, sum_const]

omit [DecidableEq ι] [Nonempty A] in
theorem sweepT_time (st : Store A ι) (c : ℝ) (H k h : ℕ) :
    (sweepT st c H k h).time = ∑ j ∈ Ico h H, (k * (targetCost (Fintype.card ι)
      (Fintype.card A) H j + 2 * Fintype.card ι) + 2 * Fintype.card ι ^ 2) := by
  by_cases hh : h < H
  · rw [sweepT, dite_eq_left hh, sum_eq_sum_Ico_succ_bot hh]
    simp only [TimeM.time_bind, TimeM.time_pure, stageT_time, sweepT_time st c H k (h + 1)]
    ring
  · rw [sweepT, dite_eq_right hh, Ico_eq_empty (by omega)]
    rfl
termination_by H - h

omit [DecidableEq ι] in
theorem stepT_time (φ : S × A → EuclideanSpace ℝ ι) (ω : ℕ → ℕ → S × A) (st : Store A ι)
    (c : ℝ) (H k : ℕ) (wts : ℕ → ι → ℝ) (h : ℕ) :
    (stepT φ ω st c H k wts h).time = Fintype.card A + Fintype.card A * evalCost (Fintype.card ι) +
      (Fintype.card A - 1) + updateCost (Fintype.card ι) := by
  simp [stepT, featuresT, argmaxT, evalT_time, updateT_time, TimeM.time_bind, sum_const,
    card_univ, add_assoc]

theorem runT_time (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (runT φ r lam β ω K).time =
      1 + ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [runT, sum_range_succ]
    simp only [TimeM.time_bind, TimeM.time_pure, ih, episodeT, stagesT, sweepT_time, stepT_time,
      stepCost, ← range_eq_Ico, sum_add_distrib]
    ring

theorem sweepT_ret (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ)
    (β : ℕ → ℝ) (ω : ℕ → ℕ → S × A) (st : Store A ι) (k : ℕ)
    (hfeat : ∀ τ < k, ∀ h < H, ∀ b, st.feat τ h b = (φ ((ω τ h).1, b)).ofLp)
    (hact : ∀ τ < k, ∀ h < H, st.act τ h = (ω τ h).2)
    (hrew : ∀ τ < k, ∀ h : Fin H, st.rew τ h = r h (ω τ h))
    (hinv : ∀ h < H, st.inv h = (gramMatrix φ lam ω k h)⁻¹) (h j : ℕ) (hj : j < H) (hhj : h ≤ j) :
    (sweepT st (β k) H k h).ret j = weight φ r lam β ω k ⟨j, hj⟩ := by
  have hh : h < H := lt_of_le_of_lt hhj hj
  rw [sweepT, dite_eq_left hh]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rcases eq_or_lt_of_le hhj with rfl | hlt
  · rw [Function.update_self]
    simp only [stageT, sumT, mulVecT, TimeM.ret_bind]
    rw [weight, hinv h hj]
    congr 1
    refine sum_congr rfl fun τ hτ => ?_
    have hτk := mem_range.1 hτ
    rw [hact τ hτk h hj, hfeat τ hτk h hj]
    congr 1
    rw [targetT_ret, target, hrew τ hτk ⟨h, hj⟩]
    congr 1
    split_ifs with hj1
    · congr 1
      funext b
      rw [sweepT_ret φ r lam β ω st k hfeat hact hrew hinv (h + 1) (h + 1) hj1 le_rfl,
        evalT_ret, hinv (h + 1) hj1, hfeat τ hτk (h + 1) hj1 b]
      exact (qValue_eq φ r lam β ω k ⟨h + 1, hj1⟩ _).symm
    · simp [qValue_of_le φ r lam β ω (not_lt.1 hj1)]
  · rw [Function.update_of_ne hlt.ne']
    exact sweepT_ret φ r lam β ω st k hfeat hact hrew hinv (h + 1) j hj hlt
termination_by H - h

omit [Fintype A] [Nonempty A] in
-- The inverse Gram matrices maintained by Sherman–Morrison updates are the iterates of recursive
-- least squares, which are the inverses of the Gram matrices when `λ > 0`.
theorem rls_snd_eq_gramMatrix_inv (φ : S × A → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 < lam)
    (ω : ℕ → ℕ → S × A) (k h : ℕ) (y : ℕ → ℝ) :
    (rls (fun τ => (φ (ω τ h)).ofLp) y 0 (lam⁻¹ • (1 : Matrix ι ι ℝ)) k).2 =
      (gramMatrix φ lam ω k h)⁻¹ := by
  rw [rls_snd_eq_inv (PosDef.one.smul (inv_pos.mpr hlam)), rlsInformation,
    inv_smul_one (inv_ne_zero hlam.ne'), inv_inv, gramMatrix]

theorem runT_ret (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (∀ τ < K, ∀ h < H, ∀ b, (runT φ r lam β ω K).ret.1.feat τ h b = (φ ((ω τ h).1, b)).ofLp) ∧
    (∀ τ < K, ∀ h, (runT φ r lam β ω K).ret.1.act τ h = (ω τ h).2) ∧
    (∀ τ < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.1.rew τ h = r h (ω τ h)) ∧
    (∀ h < H, (runT φ r lam β ω K).ret.1.inv h =
      (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).2) ∧
    (0 < lam → ∀ k < K, ∀ h < H, (runT φ r lam β ω K).ret.2 k h =
      greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) := by
  induction K with
  | zero =>
    refine ⟨fun τ hτ => absurd hτ (Nat.not_lt_zero _), fun τ hτ => absurd hτ (Nat.not_lt_zero _),
      fun τ hτ => absurd hτ (Nat.not_lt_zero _), fun h _ => rfl,
      fun _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨hfeat, hact, hrew, hinv, hgreedy⟩ := ih
    set p := (runT φ r lam β ω K).ret with hp
    have hret : (runT φ r lam β ω (K + 1)).ret = ((episodeT φ r β ω p.1 K).ret.1,
        Function.update p.2 K (episodeT φ r β ω p.1 K).ret.2) := rfl
    rw [hret]
    refine ⟨fun τ hτ h hh b => ?_, fun τ hτ h => ?_, fun τ hτ h => ?_, fun h hh => ?_,
      fun hlam k hk h hh => ?_⟩
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, Function.update_of_ne hτ.ne]
        exact hfeat τ hτ h hh b
      · simp [episodeT, stagesT, stepT, featuresT]
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, Function.update_of_ne hτ.ne]
        exact hact τ hτ h
      · simp [episodeT]
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, Function.update_of_ne hτ.ne]
        exact hrew τ hτ h
      · simp [episodeT, h.2]
    · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, stagesT, stepT, featuresT,
        ite_eq_left hh]
      rw [updateT_ret _ _ 0 (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).1,
        hinv h hh]
      rfl
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with hk | rfl
      · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, Function.update_of_ne hk.ne]
        exact hgreedy hlam k hk h hh
      · simp only [episodeT, TimeM.ret_bind, TimeM.ret_pure, Function.update_self, stagesT,
          stepT, argmaxT, featuresT]
        congr 1
        funext b
        rw [evalT_ret, sweepT_ret φ r lam β ω p.1 k hfeat (fun τ hτ h _ => hact τ hτ h) hrew
          (fun h hh => by rw [hinv h hh, rls_snd_eq_gramMatrix_inv φ hlam]) 0 h hh (Nat.zero_le _),
          hinv h hh, rls_snd_eq_gramMatrix_inv φ hlam]
        exact (qValue_eq φ r lam β ω k ⟨h, hh⟩ _).symm

theorem stepCost_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (H k h : ℕ) :
    stepCost d n H k h ≤ 25 * d ^ 2 * n * (k + 1) := by
  have he : evalCost d ≤ 10 * d ^ 2 := by unfold evalCost; nlinarith
  have hu : updateCost d ≤ 11 * d ^ 2 := by unfold updateCost; nlinarith
  have ht : targetCost d n H h ≤ n * evalCost d + n := by unfold targetCost; split_ifs <;> omega
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hn2 : n ≤ d ^ 2 * n := Nat.le_mul_of_pos_left n (by positivity)
  have hd2n : d ^ 2 ≤ d ^ 2 * n := Nat.le_mul_of_pos_right _ hn
  have hne : n * evalCost d ≤ 10 * (d ^ 2 * n) := by
    calc n * evalCost d ≤ n * (10 * d ^ 2) := Nat.mul_le_mul_left n he
      _ = 10 * (d ^ 2 * n) := by ring
  have h1 : targetCost d n H h + 2 * d ≤ 13 * (d ^ 2 * n) := by omega
  have h2 : n + n * evalCost d + (n - 1) + updateCost d ≤ 23 * (d ^ 2 * n) := by omega
  have h3 : k * (targetCost d n H h + 2 * d) ≤ k * (13 * (d ^ 2 * n)) := Nat.mul_le_mul_left k h1
  unfold stepCost
  nlinarith

theorem storage_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (H K : ℕ) :
    H * d ^ 2 + H * d + K * H + K * H * n * d + K * H ≤ 3 * (d ^ 2 * H + d * n * (K * H)) := by
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have h1 : K * H ≤ K * H * n * d := by
    calc K * H = K * H * 1 * 1 := by ring
      _ ≤ K * H * n * d := by gcongr
  nlinarith


/-- **Running time of LSVI-UCB.** Count operations in Cslib's cost monad `TimeM`: one unit for
each addition, subtraction, multiplication, reciprocal, square root and comparison of real numbers
and for each evaluation of the feature map; reading and writing stored numbers, receiving states
and rewards, and bookkeeping are free, and vector operations cost their scalar operations
($2d$ for a dot product of vectors of length $d$, $2d^2$ for a product of a $d \times d$ matrix and
a vector). Let $d = |\iota| \ge 1$ be the dimension of the features, $n = |A| \ge 1$ the number of
actions, $H$ the horizon, $\lambda \in \mathbb{R}$, $(\beta_k)_k$ bonus multipliers, $\omega$ a
history, $\omega(k, h) = (x^k_h, a^k_h)$, and $K$ a number of episodes. Run LSVI-UCB on $\omega$
with Sherman–Morrison updates of the inverse Gram matrices, storing the feature vectors of all
actions at the visited states, the actions taken and the rewards (`runT`).

1. The run performs $1 + \sum_{k < K} \sum_{h < H} c(k, h)$ operations, where
   $c(k, h) = k (t_h + 2d) + 2d^2 + n + n e + (n - 1) + u$ is the cost of step $h$ of episode $k$:
   stage $h$ of the backward sweep, with $k$ regression targets of cost
   $t_h = n e + (n - 1) + 1$ each for $h < H - 1$ (the maxima over the actions of the values of
   stage $h + 1$) and $t_{H-1} = 1$, their weighted sum and one matrix-vector product; then the $n$
   evaluations of the feature map at the current state, the $n$ evaluations of the optimistic
   value, of cost $e = 2d^2 + 4d + 4$ each, the $n - 1$ comparisons of the greedy choice and the
   Sherman–Morrison update, of cost $u = 6d^2 + 3d + 2$.
2. Each step costs $c(k, h) \le 25 d^2 n (k + 1)$, so at most $25 d^2 n K$ in a run of $K$
   episodes.
3. The $K$ episodes cost at most $1 + 25 d^2 n K T$ operations, with $T = KH$ steps. The bounds
   do not involve the states.
4. If $\lambda > 0$, the run computes LSVI-UCB: after $K$ episodes its matrix of stage $h < H$ is
   the iterate of the recursive least-squares (Sherman–Morrison) updates from $\lambda^{-1} I$,
   equal to $(\Lambda^K_h)^{-1}$; at stage $h < H$ of episode $k < K$ it chooses the greedy action
   (`greedy`, the first maximizer in a fixed enumeration of the actions) for $Q^k_h$ at $x^k_h$;
   and a history whose actions are the ones it chooses is a run of LSVI-UCB.
5. After $K$ episodes its memory holds, at the stages $h < H$ of the episodes $\tau < K$, the
   feature vectors $\phi(x^\tau_h, b)$ of all actions $b$, the actions $a^\tau_h$ and the rewards
   $r_h(x^\tau_h, a^\tau_h)$. Counting one cell per number or action, these entries, the $H$
   matrices of size $d \times d$ and the $H$ weight vectors of a sweep take
   $Hd^2 + Hd + KH + KHnd + KH \le 3 (d^2 H + d n T)$ cells.
6. For all initial states $x^k_0 = \mathrm{init}(k)$ and transitions
   $x^k_{h+1} = \mathrm{env}(k, h, x^k_h, a^k_h)$ there is a run of LSVI-UCB (`run`), and for
   $\lambda > 0$ the program chooses its actions.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, the remark after Theorem 3.1: the
algorithm stores $\Lambda_h$, $w_h$, the rewards and $\{\phi(x^k_h, a)\}_{a \in A}$, in
$O(d^2 H + d A T)$ space, and with the Sherman–Morrison formula takes $O(d^2 A K)$ time per step,
$O(d^2 A K T)$ in total. -/
theorem runT_spec [Nonempty ι] (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ)
    (lam : ℝ) (β : ℕ → ℝ) (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (runT φ r lam β ω K).time =
        1 + ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h ∧
    (∀ k h, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
      25 * Fintype.card ι ^ 2 * Fintype.card A * (k + 1)) ∧
    (runT φ r lam β ω K).time ≤ 1 + 25 * Fintype.card ι ^ 2 * Fintype.card A * K * (K * H) ∧
    (0 < lam →
      (∀ h < H, (runT φ r lam β ω K).ret.1.inv h =
          (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).2 ∧
        (runT φ r lam β ω K).ret.1.inv h = (gramMatrix φ lam ω K h)⁻¹) ∧
      (∀ k < K, ∀ h < H, (runT φ r lam β ω K).ret.2 k h =
        greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) ∧
      ((∀ k < K, ∀ h < H, (ω k h).2 = (runT φ r lam β ω K).ret.2 k h) →
        IsRun φ r lam β ω K)) ∧
    (∀ τ < K, ∀ h < H, ∀ b, (runT φ r lam β ω K).ret.1.feat τ h b = (φ ((ω τ h).1, b)).ofLp) ∧
    (∀ τ < K, ∀ h, (runT φ r lam β ω K).ret.1.act τ h = (ω τ h).2) ∧
    (∀ τ < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.1.rew τ h = r h (ω τ h)) ∧
    H * Fintype.card ι ^ 2 + H * Fintype.card ι + K * H +
        K * H * Fintype.card A * Fintype.card ι + K * H ≤
      3 * (Fintype.card ι ^ 2 * H + Fintype.card ι * Fintype.card A * (K * H)) ∧
    ∀ (init : ℕ → S) (env : ℕ → ℕ → S × A → S),
      IsRun φ r lam β (run φ r lam β init env) K ∧ (∀ k, (run φ r lam β init env k 0).1 = init k) ∧
      (∀ k h, (run φ r lam β init env k (h + 1)).1 = env k h (run φ r lam β init env k h)) ∧
      (0 < lam → ∀ k < K, ∀ h < H,
        (runT φ r lam β (run φ r lam β init env) K).ret.2 k h =
          (run φ r lam β init env k h).2) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hn : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨hfeat, hact, hrew, hinv, hgreedy⟩ := runT_ret φ r lam β ω K
  have hgr : 0 < lam → ∀ k < K, ∀ h < H, (runT φ r lam β ω K).ret.2 k h =
      greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b) := hgreedy
  refine ⟨runT_time φ r lam β ω K, fun k h => stepCost_le hd hn H k h, ?_,
    fun hlam => ⟨fun h hh =>
      ⟨hinv h hh, (hinv h hh).trans (rls_snd_eq_gramMatrix_inv φ hlam ω K h _)⟩,
      hgr hlam, fun hω k hk h hh b => ?_⟩, hfeat, hact, hrew, storage_le hd hn H K,
    fun init env => ⟨isRun_run φ r lam β init env K, run_init φ r lam β init env,
      run_succ φ r lam β init env, fun hlam k hk h hh => ?_⟩⟩
  · rw [runT_time]
    have hsum : ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
        ∑ k ∈ range K, ∑ h ∈ range H, 25 * Fintype.card ι ^ 2 * Fintype.card A * K := by
      refine sum_le_sum fun k hk => sum_le_sum fun h _ => (stepCost_le hd hn H k h).trans ?_
      exact Nat.mul_le_mul_left _ (mem_range.1 hk)
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    nlinarith
  · have e : ω k h = ((ω k h).1, greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) :=
      Prod.ext rfl ((hω k hk h hh).trans (hgr hlam k hk h hh))
    conv_rhs => rw [e]
    exact le_greedy (fun b => qValue φ r lam β ω k h ((ω k h).1, b)) b
  · rw [(runT_ret φ r lam β (run φ r lam β init env) K).2.2.2.2 hlam k hk h hh, run_eq φ r lam β
      init env k h]

end Cost

end Cslib.MachineLearning.LSVIUCB
