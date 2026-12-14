/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import CSLibExt.MachineLearning.Regression.RecursiveLeastSquares
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.MinMax
import Mathlib.Data.List.GetD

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

* `gramMatrix φ lam ω k h`: the Gram matrix `Λ^k_h = λ I + ∑_{τ<k} φ^τ_h (φ^τ_h)ᵀ`, the
  `ellipticalGram` of the features started at `λ I`.
* `weight φ r lam β ω k h`: the weights `w^k_h`.
* `qValue φ r lam β ω k h`: the optimistic action values `Q^k_h`.
* `IsRun φ r lam β ω K`: `ω` is a run of LSVI-UCB for `K` episodes, its actions greedy for the
  values `Q^k_h`.
* `runT φ r lam β ω K`: LSVI-UCB in Cslib's cost monad `TimeM`, replaying `ω`, with
  Sherman–Morrison updates of its matrices (the inverse Gram matrices when `λ > 0`) and a finite
  memory: `H` matrices, `H` weight vectors and one record per episode of the feature vectors of all
  actions at the visited states, the actions taken and the rewards.

## Main results

* `sweep_spec`: in the first episode `Λ^0_h = λ I` and `w^0_h = 0`; `Λ^k_h = Xᵀ X + λ I` and
  `w^k_h` is the ridge estimate (`ridgeEstimate`) of the targets; for `λ > 0`, `Λ^k_h` is positive
  definite and `w^k_h` is the unique minimizer of the ridge objective (`ridge`); the values
  `Q^k_h` need not be linear in the features; they depend only on the episodes before `k`, so not
  on the initial state of episode `k`; and they depend on the history only through the stored
  feature vectors, actions and rewards.
* `runT_spec`: the exact operation count of `runT`; for `d ≥ 1` and `|A| ≥ 1`, at most
  `25 d² |A| (k + 1)` for step `h` of episode `k` and `1 + 25 d² |A| K T` for `K` episodes
  (`T = KH`), whatever the states; the memory's matrices are the Sherman–Morrison iterates, and
  for `λ > 0` they are the inverse Gram matrices and the program chooses the greedy actions; after
  `K` episodes the memory holds `K` records and `H d² + H d + K H (|A| d + 2)` cells, at most
  `3 (d² H + d |A| T)` for `d ≥ 1` and `|A| ≥ 1`; and runs exist for all initial states and
  transitions (`run`).

## Cost model

Time is counted in `TimeM`: one unit for each addition, subtraction, multiplication, reciprocal,
square root and comparison of real numbers and for each evaluation of the feature map. Reading and
writing stored numbers, receiving states and rewards, choosing branches and loop bookkeeping are
free. Vector operations are charged their scalar operations: `2d` for a dot product (`d`
multiplications and `d` additions into a running sum), `2d²` for a product of a `d × d` matrix and
a vector, `2d` for adding a multiple of a vector to a running sum; the maximum and the greedy
choice among `|A|` computed values cost those computations and `|A| - 1` comparisons. The program
computes at the stages `h < H` only. Space is the number of cells of the program's memory, one per
stored real number and per stored action (`Store.cells`), counted from the memory the program
returns: `H d²` for the matrices, `H d` for the weights and `H (|A| d + 2)` for each
record. The transient values of a step (a running sum, a matrix-vector product) are not counted.
The counts are of operations and cells, not of bits or wall time.

## Implementation notes

* The suprema over the actions are `⨆ b`, the maximum for a finite nonempty set of actions;
  matrix inverses and square roots follow Lean's conventions (`0` for a singular matrix or a
  negative number), which `λ > 0` makes irrelevant.
* The greedy action of a run built here (`greedy`) is the first maximizer in the list
  `Finset.univ.toList`; `IsRun` allows any maximizer.
* The Gram matrices are `ellipticalGram` (`CSLibExt.MachineLearning.LinearBandit`). The
  Sherman–Morrison update is the matrix step `rlsStep` of recursive least squares
  (`MathlibExt.Analysis.Control.RecursiveLeastSquares`), whose iterates from `λ⁻¹ I` are the
  inverses of the Gram matrices when `λ > 0` (`rls_snd_eq_inv`). The ridge facts use `ridge`,
  `ridgeEstimate`, `ridge_le_ridgeEstimate`, `eq_ridgeEstimate_of_ridge_le` and `designMatrix`
  (`CSLibExt.MachineLearning.Regression`).
* `run`, which builds a run for given initial states and transitions, is undocumented;
  `runT_spec` states what it does.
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
  Cslib.MachineLearning.LinearBandit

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
  \qquad \phi^\tau_h = \phi(x^\tau_h, a^\tau_h),$$

the Gram matrix `ellipticalGram` of the vectors $\phi^\tau_h$ started at $\lambda I$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1, line 4. -/
noncomputable def gramMatrix (k h : ℕ) : Matrix ι ι ℝ :=
  ellipticalGram (lam • 1) (fun τ => (φ (ω τ h)).ofLp) k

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
(\phi^\tau_h)^{\mathsf T}$, $\phi^\tau_h = \phi(x^\tau_h, a^\tau_h)$ and $Q^k_H = 0$. Lean's
conventions apply: the supremum over the actions is their maximum when they are finitely many and
at least one, and $0$ when there is none; the inverse of a singular matrix is $0$.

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

/-- **Runs of LSVI-UCB.** Let $S$ and $A$ be sets of states and actions, $H$ the horizon,
$\phi : S \times A \to \mathbb{R}^\iota$ a feature map into the Euclidean space of a finite type
$\iota$, $r_h$ the rewards of the stages $h < H$, $\lambda \in \mathbb{R}$ and $(\beta_k)_k$ bonus
multipliers. A history $\omega$, $\omega(k, h) = (x^k_h, a^k_h)$ with episodes
and stages numbered from $0$, is a run of LSVI-UCB for $K$ episodes if, in every episode $k < K$
and at every stage $h < H$, the action is greedy for the optimistic action values of episode $k$:

$$Q^k_h(x^k_h, b) \le Q^k_h(x^k_h, a^k_h) \qquad \text{for every action } b,$$

where $Q^k_h$ comes from the backward sweep over the episodes $\tau < k$ of $\omega$. The
definition constrains only the actions: the initial states $x^k_0$ are arbitrary, as when an
adversary chooses them, and the next states $x^k_{h+1}$ are the ones the environment returns,
which an episodic Markov decision process draws from its transition kernel at
$(x^k_h, a^k_h)$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the protocol) and
Algorithm 1, lines 1–8. The source takes a measurable state space, a finite action set and rewards
in $[0, 1]$, and numbers episodes and steps from $1$; here $S$ and $A$ are any sets, the rewards any
real functions, and $\lambda$ and the $\beta_k$ any real numbers.

Source claims: Jin and coauthors assume that "$\mathcal{S}$ is a measurable space with possibly
infinite number of elements and $\mathcal{A}$ is a finite set with cardinality $A$", that
"$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ is the deterministic reward function at step
$h$" and that "In each episode, an initial state $x_1$ is picked arbitrarily by an adversary."
(Section 2, p. 4). They describe the algorithm as "an optimistic modification of Least-Square
Value Iteration (LSVI), where the optimism is realized by Upper-Confidence Bounds (UCB)", and
write: "Line 6 specifies the dependency of the action-value function $Q_h$ on the parameters
$\mathbf{w}_h$ and $\Lambda_h$, and no actual updates need to be performed." and "Algorithm 1
additionally adds an UCB bonus term of form
$\beta(\boldsymbol{\phi}^\top \Lambda_h^{-1} \boldsymbol{\phi})^{1/2}$ to encourage exploration,
where $\Lambda_h$ is the Gram matrix of the regularized least-squares problem, and $\beta$ is a
scalar." (Section 3, p. 6). -/
def IsRun (K : ℕ) : Prop :=
  ∀ k < K, ∀ h < H, ∀ b : A,
    qValue φ r lam β ω k h ((ω k h).1, b) ≤ qValue φ r lam β ω k h (ω k h)

theorem gramMatrix_zero (h : ℕ) : gramMatrix φ lam ω 0 h = lam • 1 :=
  ellipticalGram_zero _ _

theorem weight_zero (h : Fin H) : weight φ r lam β ω 0 h = 0 := by
  simp [weight]

theorem gramMatrix_eq (k h : ℕ) :
    gramMatrix φ lam ω k h = (designMatrix (fun τ => (φ (ω τ h)).ofLp) k)ᵀ *
      designMatrix (fun τ => (φ (ω τ h)).ofLp) k + lam • 1 := by
  rw [designMatrix_transpose_mul, gramMatrix, ellipticalGram, add_comm]

theorem gramMatrix_posDef {lam : ℝ} (hlam : 0 < lam) (k h : ℕ) :
    (gramMatrix φ lam ω k h).PosDef :=
  ellipticalGram_posDef (PosDef.one.smul hlam) _ k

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
      unfold gramMatrix ellipticalGram
      exact congrArg _ (sum_congr rfl fun τ hτ => by beta_reduce; rw [hfeat τ hτ])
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

theorem qValue_zero_not_linear {lam : ℝ} (hlam : 0 < lam) (hβ : 0 < β 0) (h : Fin H)
    {xa₁ xa₂ : S × A} (h₁ : φ xa₁ ≠ 0) (h₂ : φ xa₂ = -φ xa₁) :
    ¬ ∃ θ : EuclideanSpace ℝ ι, ∀ xa, qValue φ r lam β ω 0 h xa = ⟪φ xa, θ⟫_ℝ := by
  rintro ⟨θ, hθ⟩
  set v := (φ xa₁).ofLp
  have hv : v ≠ 0 := fun h0 => h₁ (by simpa [v] using congrArg (WithLp.toLp 2) h0)
  have hq : ∀ xa, qValue φ r lam β ω 0 h xa =
      min (β 0 * √(lam⁻¹ * ((φ xa).ofLp ⬝ᵥ (φ xa).ofLp))) H := fun xa => by
    have hinv : (lam • (1 : Matrix ι ι ℝ))⁻¹ = lam⁻¹ • 1 := by
      let _ := invertibleOfNonzero hlam.ne'
      rw [Matrix.inv_smul _ lam (by simp), inv_one, invOf_eq_inv]
    rw [qValue_eq, weight_zero, gramMatrix_zero, hinv, zero_dotProduct, zero_add,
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
2. Let $X$ be the matrix with the rows $(\phi^\tau_h)^{\mathsf T}$, $\tau < k$, and
   $y_\tau = y^k_h(\tau)$. For every $\lambda$, $\Lambda^k_h = X^{\mathsf T} X + \lambda I$, the
   weights $w^k_h$ are the ridge estimate $(X^{\mathsf T} X + \lambda I)^{-1} X^{\mathsf T} y$ (the
   inverse of a singular matrix being $0$), and the ridge objective is
   $R(w) = \sum_{\tau < k} (y^k_h(\tau) - w^{\mathsf T} \phi^\tau_h)^2 + \lambda \lVert w
   \rVert_2^2$. If $\lambda > 0$, then $\Lambda^k_h$ is positive definite and $w^k_h$ is the unique
   minimizer of $R$ over $w \in \mathbb{R}^\iota$.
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
    (∀ (k : ℕ) (h : Fin H),
      let X := designMatrix (fun τ => (φ (ω τ h)).ofLp) k
      let y := fun τ : Fin k => target φ r lam β ω k h τ
      gramMatrix φ lam ω k h = Xᵀ * X + lam • 1 ∧
      weight φ r lam β ω k h = ridgeEstimate X y lam ∧
      (∀ w, ridge X y lam w =
        ∑ τ ∈ range k, (target φ r lam β ω k h τ - w ⬝ᵥ (φ (ω τ h)).ofLp) ^ 2 + lam * (w ⬝ᵥ w)) ∧
      (0 < lam → (gramMatrix φ lam ω k h).PosDef ∧
        (∀ w, ridge X y lam (weight φ r lam β ω k h) ≤ ridge X y lam w) ∧
        ∀ w, ridge X y lam w ≤ ridge X y lam (weight φ r lam β ω k h) →
          w = weight φ r lam β ω k h)) ∧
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
  refine ⟨fun h => ⟨gramMatrix_zero φ lam ω h, weight_zero φ r lam β ω h⟩, fun k h => ?_,
    fun hlam hβ h z z' hz hz' => qValue_zero_not_linear φ r β ω hlam hβ h hz hz',
    fun k ω' hω => funext fun h => qValue_congr_past φ r lam β ω hω h,
    fun S' φ' r' ω' k hφ ha hr h z z' hzz' =>
      qValue_congr_features φ r lam β ω hφ ha hr h hzz'⟩
  intro X y
  have hw := weight_eq_ridgeEstimate φ r lam β ω k h
  refine ⟨gramMatrix_eq φ lam ω k h, hw, fun w => ridge_eq_sum φ lam ω k h _ w,
    fun hlam => ⟨gramMatrix_posDef φ ω hlam k h, fun w => hw ▸ ridge_le_ridgeEstimate X y hlam w,
      fun w hle => hw ▸ eq_ridgeEstimate_of_ridge_le X y hlam (hw ▸ hle)⟩⟩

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

/-! ### Operation counts and memory -/

section Cost

open Cslib.Algorithms.Lean MathlibExt.Analysis.Control.RecursiveLeastSquares

-- `TimeM` binds values of one universe, so the actions and the feature indices are types of
-- `Type` here.
variable {S : Type*} {A ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ}

-- The memory of the program, finite data: `invs h` is the current matrix of stage `h < H`, the
-- Sherman–Morrison iterate (the inverse Gram matrix when `λ > 0`), `weights h` the weights of
-- stage `h` from the last sweep, and `records` holds one record per past episode, which gives at
-- each stage `h < H` the feature vectors of all actions at the state, the action taken and the
-- reward received.
structure Store (A ι : Type) (H : ℕ) where
  invs : Fin H → Matrix ι ι ℝ
  weights : Fin H → ι → ℝ
  records : List (Fin H → (A → ι → ℝ) × A × ℝ)

-- The number of cells of the memory, one per real number and per action: `H d²` for the matrices,
-- `H d` for the weights, and `H (|A| d + 2)` for each record.
def Store.cells [Fintype A] (st : Store A ι H) : ℕ :=
  H * Fintype.card ι ^ 2 + H * Fintype.card ι +
    st.records.length * (H * (Fintype.card A * Fintype.card ι + 2))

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

-- Running one computation at each of the stages `0, …, H - 1`, and at no other stage.
noncomputable def stagesT {X : Type} (H : ℕ) (f : ℕ → TimeM ℕ X) : TimeM ℕ (Fin H → X) :=
  ⟨fun h => (f h).ret, ∑ h : Fin H, (f h).time⟩

-- The value `min (wᵀ v + c (vᵀ M v)^{1/2}, H)` at the feature vector `v`: two dot products, a
-- matrix-vector product, a square root, a multiplication, an addition and a minimum.
noncomputable def evalT (c : ℝ) (H : ℕ) (w : ι → ℝ) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    TimeM ℕ ℝ := do
  let s ← dotT w v
  let u ← mulVecT M v
  let q ← dotT v u
  TimeM.tick 4
  pure (min (s + c * √q) H)

-- The Sherman–Morrison update `M - (M v)(vᵀ M) / (1 + vᵀ M v)` of a matrix `M` (if `M` is the
-- inverse of a matrix `G` and `1 + vᵀ M v ≠ 0`, it is the inverse of `G + v vᵀ`): the products
-- `M v` and `vᵀ M`, the dot product `vᵀ (M v)`, the sum `1 + vᵀ M v` and its reciprocal, `d`
-- multiplications scaling `M v`, `d²` multiplications for the outer product and `d²` subtractions.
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

-- Reading the memory, which costs nothing: the record of episode `τ` (zeros for an episode with no
-- record), and in it the features, the action and the reward of stage `h`, and the matrix of stage
-- `h` (`0` for `h ≥ H`).
noncomputable def Store.record (st : Store A ι H) (τ : ℕ) : Fin H → (A → ι → ℝ) × A × ℝ :=
  st.records.getD τ fun _ => (0, Classical.arbitrary A, 0)

noncomputable def Store.feat (st : Store A ι H) (τ h : ℕ) (b : A) : ι → ℝ :=
  if hh : h < H then (st.record τ ⟨h, hh⟩).1 b else 0

noncomputable def Store.act (st : Store A ι H) (τ h : ℕ) : A :=
  if hh : h < H then (st.record τ ⟨h, hh⟩).2.1 else Classical.arbitrary A

noncomputable def Store.rew (st : Store A ι H) (τ h : ℕ) : ℝ :=
  if hh : h < H then (st.record τ ⟨h, hh⟩).2.2 else 0

noncomputable def Store.inv (st : Store A ι H) (h : ℕ) : Matrix ι ι ℝ :=
  if hh : h < H then st.invs ⟨h, hh⟩ else 0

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
noncomputable def targetT (st : Store A ι H) (c : ℝ) (h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    TimeM ℕ ℝ := do
  let m ← if h + 1 < H then maxT fun b => evalT c H wn (st.inv (h + 1)) (st.feat τ (h + 1) b)
    else pure 0
  TimeM.tick 1
  pure (st.rew τ h + m)

-- Stage `h` of the backward sweep of episode `k`: the weights `M ∑_{τ<k} y_τ φ^τ_h`.
noncomputable def stageT (st : Store A ι H) (c : ℝ) (k h : ℕ) (wn : ι → ℝ) :
    TimeM ℕ (ι → ℝ) := do
  let b ← sumT k (targetT st c h wn) fun τ => st.feat τ h (st.act τ h)
  mulVecT (st.inv h) b

-- The backward sweep from stage `h`: the weights of the stages `h, …, H - 1` (and the zero vector,
-- computed by nothing, at the other stages).
noncomputable def sweepT (st : Store A ι H) (c : ℝ) (k h : ℕ) : TimeM ℕ (ℕ → ι → ℝ) :=
  if hh : h < H then do
    let wts ← sweepT st c k (h + 1)
    let w ← stageT st c k h (wts (h + 1))
    pure (Function.update wts h w)
  else pure fun _ => 0
termination_by H - h

-- Step `h` of episode `k` after the sweep: the features of the actions at the current state, the
-- greedy action, and the Sherman–Morrison update of the matrix of stage `h` with the feature
-- vector of the action taken.
noncomputable def stepT (φ : S × A → EuclideanSpace ℝ ι) (ω : ℕ → ℕ → S × A) (st : Store A ι H)
    (c : ℝ) (k : ℕ) (wts : ℕ → ι → ℝ) (h : ℕ) :
    TimeM ℕ ((A → ι → ℝ) × A × Matrix ι ι ℝ) := do
  let f ← featuresT φ (ω k h).1
  let a ← argmaxT fun b => evalT c H (wts h) (st.inv h) (f b)
  let M ← updateT (st.inv h) (f (ω k h).2)
  pure (f, a, M)

-- Episode `k`: the backward sweep, then the steps `0, …, H - 1`. The memory keeps the updated
-- matrices and the weights of the sweep, and appends the record of the episode: at each stage the
-- feature vectors, the action taken and the reward.
noncomputable def episodeT (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (st : Store A ι H) (k : ℕ) : TimeM ℕ (Store A ι H × (Fin H → A)) := do
  let wts ← sweepT st (β k) k 0
  let out ← stagesT H (stepT φ ω st (β k) k wts)
  pure (⟨fun h => (out h).2.2, fun h => wts h,
      st.records ++ [fun h => ((out h).1, (ω k h).2, r h (ω k h))]⟩, fun h => (out h).2.1)

/-- **LSVI-UCB with operation counts.** LSVI-UCB as a computation in Cslib's cost monad
`TimeM`, replaying a history $\omega(k, h) = (x^k_h, a^k_h)$ for $K$ episodes, with feature map
$\phi$, rewards $r_h$, $\lambda \in \mathbb{R}$ and bonus multipliers $\beta_k$. It charges one
unit for each addition, subtraction, multiplication, reciprocal, square root and comparison of real
numbers and for each evaluation of $\phi$, and $2d$ for a dot product of vectors of length
$d = |\iota|$ and $2d^2$ for a product of a $d \times d$ matrix with a vector; reading and writing
stored numbers, receiving states and rewards, and bookkeeping are free. Its memory holds, for each
stage $h < H$, a matrix $M_h$ and a weight vector, and one record per past episode, which gives at
each stage $h < H$ the feature vectors of all actions at the state, the action taken and the
reward. It starts with $M_h = \lambda^{-1} I$ (one reciprocal), zero weights and no record. In
episode $k$:

1. for $h = H - 1, \dots, 0$ it computes the weights
   $w_h = M_h \sum_{\tau < k} y_\tau \phi(x^\tau_h, a^\tau_h)$ from the records, with
   $y_\tau = r_h(x^\tau_h, a^\tau_h) + \max_b q_{h+1}(\phi(x^\tau_{h+1}, b))$ for $h < H - 1$
   and $y_\tau = r_h(x^\tau_h, a^\tau_h)$ for $h = H - 1$, where
   $q_h(v) = \min\{w_h^{\mathsf T} v + \beta_k (v^{\mathsf T} M_h v)^{1/2}, H\}$;
2. at each stage $h < H$ it evaluates $\phi$ at the actions at $x^k_h$, chooses the greedy action
   for $q_h$ (the first maximizer in a fixed enumeration of the actions), and replaces $M_h$ by the
   Sherman–Morrison update $M_h - (M_h v)(v^{\mathsf T} M_h) / (1 + v^{\mathsf T} M_h v)$ with
   $v = \phi(x^k_h, a^k_h)$, the feature vector of the action $a^k_h$ that $\omega$ records;
3. it keeps the weights $w_h$ and appends the record of episode $k$.

It returns its memory and the actions it chose. The program replays $\omega$: it takes the states
and the actions from $\omega$, whatever actions it chooses. Lean's conventions apply:
$\lambda^{-1} = 0$ for $\lambda = 0$, the square root of a negative number is $0$, and
$(1 + v^{\mathsf T} M_h v)^{-1} = 0$ when $1 + v^{\mathsf T} M_h v = 0$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1 and the remark after
Theorem 3.1 (storage and the Sherman–Morrison formula). -/
noncomputable def runT (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ)
    (β : ℕ → ℝ) (ω : ℕ → ℕ → S × A) : ℕ → TimeM ℕ (Store A ι H × (ℕ → Fin H → A))
  | 0 => do
      TimeM.tick 1
      pure (⟨fun _ => lam⁻¹ • 1, fun _ => 0, []⟩, fun _ _ => Classical.arbitrary A)
  | K + 1 => do
      let p ← runT φ r lam β ω K
      let q ← episodeT φ r β ω p.1 K
      pure (q.1, Function.update p.2 K q.2)

-- The cost of a regression target at stage `h`.
def targetCost (d n H h : ℕ) : ℕ := (if h + 1 < H then n * evalCost d + (n - 1) else 0) + 1

-- The cost of step `h` of episode `k`: stage `h` of the sweep and the work after it.
def stepCost (d n H k h : ℕ) : ℕ :=
  k * (targetCost d n H h + 2 * d) + 2 * d ^ 2 + (n + n * evalCost d + (n - 1) + updateCost d)

omit [DecidableEq ι] in
theorem targetT_ret (st : Store A ι H) (c : ℝ) (h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    (targetT st c h wn τ).ret = st.rew τ h + if h + 1 < H then
      ⨆ b, (evalT c H wn (st.inv (h + 1)) (st.feat τ (h + 1) b)).ret else 0 := by
  unfold targetT
  split_ifs <;> rfl

omit [DecidableEq ι] in
theorem targetT_time (st : Store A ι H) (c : ℝ) (h : ℕ) (wn : ι → ℝ) (τ : ℕ) :
    (targetT st c h wn τ).time = targetCost (Fintype.card ι) (Fintype.card A) H h := by
  unfold targetT targetCost
  split_ifs <;>
    simp [maxT, evalT_time, TimeM.time_bind, TimeM.time_tick, sum_const, card_univ]

omit [DecidableEq ι] in
theorem stageT_time (st : Store A ι H) (c : ℝ) (k h : ℕ) (wn : ι → ℝ) :
    (stageT st c k h wn).time = k * (targetCost (Fintype.card ι) (Fintype.card A) H h +
      2 * Fintype.card ι) + 2 * Fintype.card ι ^ 2 := by
  simp [stageT, sumT, mulVecT, targetT_time, TimeM.time_bind, sum_const]

omit [DecidableEq ι] in
theorem sweepT_time (st : Store A ι H) (c : ℝ) (k h : ℕ) :
    (sweepT st c k h).time = ∑ j ∈ Ico h H, (k * (targetCost (Fintype.card ι)
      (Fintype.card A) H j + 2 * Fintype.card ι) + 2 * Fintype.card ι ^ 2) := by
  by_cases hh : h < H
  · rw [sweepT, dite_eq_left hh, sum_eq_sum_Ico_succ_bot hh]
    simp only [TimeM.time_bind, TimeM.time_pure, stageT_time, sweepT_time st c k (h + 1)]
    ring
  · rw [sweepT, dite_eq_right hh, Ico_eq_empty (by omega)]
    rfl
termination_by H - h

omit [DecidableEq ι] in
theorem stepT_time (φ : S × A → EuclideanSpace ℝ ι) (ω : ℕ → ℕ → S × A) (st : Store A ι H)
    (c : ℝ) (k : ℕ) (wts : ℕ → ι → ℝ) (h : ℕ) :
    (stepT φ ω st c k wts h).time = Fintype.card A + Fintype.card A * evalCost (Fintype.card ι) +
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
      stepCost, ← range_eq_Ico, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      card_range, smul_eq_mul]
    ring

theorem sweepT_ret (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ)
    (β : ℕ → ℝ) (ω : ℕ → ℕ → S × A) (st : Store A ι H) (k : ℕ)
    (hfeat : ∀ τ < k, ∀ h < H, ∀ b, st.feat τ h b = (φ ((ω τ h).1, b)).ofLp)
    (hact : ∀ τ < k, ∀ h < H, st.act τ h = (ω τ h).2)
    (hrew : ∀ τ < k, ∀ h : Fin H, st.rew τ h = r h (ω τ h))
    (hinv : ∀ h < H, st.inv h = (gramMatrix φ lam ω k h)⁻¹) (h j : ℕ) (hj : j < H) (hhj : h ≤ j) :
    (sweepT st (β k) k h).ret j = weight φ r lam β ω k ⟨j, hj⟩ := by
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
-- The matrices maintained by Sherman–Morrison updates from `λ⁻¹ I` are the iterates of recursive
-- least squares, which are the inverses of the Gram matrices when `λ > 0`.
theorem rls_snd_eq_gramMatrix_inv (φ : S × A → EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 < lam)
    (ω : ℕ → ℕ → S × A) (k h : ℕ) (y : ℕ → ℝ) :
    (rls (fun τ => (φ (ω τ h)).ofLp) y 0 (lam⁻¹ • (1 : Matrix ι ι ℝ)) k).2 =
      (gramMatrix φ lam ω k h)⁻¹ := by
  have hinv : (lam⁻¹ • (1 : Matrix ι ι ℝ))⁻¹ = lam • 1 := by
    let _ := invertibleOfNonzero (inv_ne_zero hlam.ne')
    rw [Matrix.inv_smul _ lam⁻¹ (by simp), inv_one, invOf_eq_inv, inv_inv]
  rw [rls_snd_eq_inv (PosDef.one.smul (inv_pos.mpr hlam)), rlsInformation, hinv, gramMatrix,
    ellipticalGram]

omit [Fintype ι] [DecidableEq ι] [Fintype A] in
-- Reading the record of episode `τ` after a record is appended to the records of the episodes
-- before `τ`, or before `τ + 1`.
private theorem record_append_of_lt (st : Store A ι H) (l : List (Fin H → (A → ι → ℝ) × A × ℝ))
    (x) {τ : ℕ} (hτ : τ < l.length) (hl : st.records = l ++ [x]) :
    st.record τ = l.getD τ fun _ => (0, Classical.arbitrary A, 0) := by
  rw [Store.record, hl, List.getD_append _ _ _ _ hτ]

omit [Fintype ι] [DecidableEq ι] [Fintype A] in
private theorem record_append_self (st : Store A ι H) (l : List (Fin H → (A → ι → ℝ) × A × ℝ))
    (x) (hl : st.records = l ++ [x]) : st.record l.length = x := by
  rw [Store.record, hl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

theorem runT_ret (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (runT φ r lam β ω K).ret.1.records.length = K ∧
    (∀ τ < K, ∀ h < H, ∀ b, (runT φ r lam β ω K).ret.1.feat τ h b = (φ ((ω τ h).1, b)).ofLp) ∧
    (∀ τ < K, ∀ h < H, (runT φ r lam β ω K).ret.1.act τ h = (ω τ h).2) ∧
    (∀ τ < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.1.rew τ h = r h (ω τ h)) ∧
    (∀ h : Fin H, (runT φ r lam β ω K).ret.1.invs h =
      (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).2) ∧
    (0 < lam → ∀ k < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.2 k h =
      greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) ∧
    (0 < lam → 0 < K → ∀ h : Fin H,
      (runT φ r lam β ω K).ret.1.weights h = weight φ r lam β ω (K - 1) h) := by
  induction K with
  | zero =>
    refine ⟨rfl, fun τ hτ => absurd hτ (Nat.not_lt_zero _),
      fun τ hτ => absurd hτ (Nat.not_lt_zero _), fun τ hτ => absurd hτ (Nat.not_lt_zero _),
      fun h => rfl, fun _ k hk => absurd hk (Nat.not_lt_zero _),
      fun _ hK => absurd hK (lt_irrefl 0)⟩
  | succ K ih =>
    obtain ⟨hlen, hfeat, hact, hrew, hinv, hgreedy, -⟩ := ih
    set p := (runT φ r lam β ω K).ret with hp
    set q := episodeT φ r β ω p.1 K with hq
    have hret : (runT φ r lam β ω (K + 1)).ret = (q.ret.1, Function.update p.2 K q.ret.2) := rfl
    -- The records after the episode, and the matrices before it, the inverse Gram matrices when
    -- `λ > 0`.
    set x : Fin H → (A → ι → ℝ) × A × ℝ := fun h =>
      ((stepT φ ω p.1 (β K) K (sweepT p.1 (β K) K 0).ret h).ret.1, (ω K h).2, r h (ω K h)) with hx
    have hrec : q.ret.1.records = p.1.records ++ [x] := rfl
    have hxK : q.ret.1.record K = x := hlen ▸ record_append_self _ _ x hrec
    have hinv' : ∀ h < H, p.1.inv h = (gramMatrix φ lam ω K h)⁻¹ ∨ ¬ 0 < lam := fun h hh => by
      by_cases hlam : 0 < lam
      · left
        rw [Store.inv, dite_eq_left hh, hinv ⟨h, hh⟩, rls_snd_eq_gramMatrix_inv φ hlam]
      · exact Or.inr hlam
    have hw : 0 < lam → ∀ j (hj : j < H), (sweepT p.1 (β K) K 0).ret j =
        weight φ r lam β ω K ⟨j, hj⟩ := fun hlam j hj =>
      sweepT_ret φ r lam β ω p.1 K hfeat hact hrew
        (fun h hh => (hinv' h hh).resolve_right (not_not.2 hlam)) 0 j hj (Nat.zero_le _)
    rw [hret]
    refine ⟨by rw [hrec, List.length_append, hlen, List.length_singleton], fun τ hτ h hh b => ?_,
      fun τ hτ h hh => ?_, fun τ hτ h => ?_, fun h => ?_, fun hlam k hk h => ?_,
      fun hlam _ h => ?_⟩
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · have := hfeat τ hτ h hh b
        rw [Store.feat, dite_eq_left hh] at this ⊢
        rwa [record_append_of_lt _ _ x (hlen ▸ hτ) hrec, ← Store.record]
      · rw [Store.feat, dite_eq_left hh, hxK]
        rfl
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · have := hact τ hτ h hh
        rw [Store.act, dite_eq_left hh] at this ⊢
        rwa [record_append_of_lt _ _ x (hlen ▸ hτ) hrec, ← Store.record]
      · rw [Store.act, dite_eq_left hh, hxK]
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hτ) with hτ | rfl
      · have := hrew τ hτ h
        rw [Store.rew, dite_eq_left h.2] at this ⊢
        rwa [record_append_of_lt _ _ x (hlen ▸ hτ) hrec, ← Store.record]
      · rw [Store.rew, dite_eq_left h.2, hxK]
    · simp only [hq, episodeT, TimeM.ret_bind, TimeM.ret_pure, stagesT, stepT, featuresT]
      rw [updateT_ret _ _ 0 (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).1,
        Store.inv, dite_eq_left h.2, hinv h]
      rfl
    · dsimp only
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hk) with hk | rfl
      · rw [Function.update_of_ne hk.ne]
        exact hgreedy hlam k hk h
      · rw [Function.update_self]
        simp only [hq, episodeT, TimeM.ret_bind, TimeM.ret_pure, stagesT, stepT, argmaxT,
          featuresT]
        congr 1
        funext b
        rw [evalT_ret, hw hlam h h.2, (hinv' h h.2).resolve_right (not_not.2 hlam)]
        exact (qValue_eq φ r lam β ω k h _).symm
    · simp only [hq, episodeT, TimeM.ret_bind, TimeM.ret_pure, Nat.add_sub_cancel]
      exact hw hlam h h.2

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

theorem cells_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (H K : ℕ) :
    H * d ^ 2 + H * d + K * H * (n * d + 2) ≤ 3 * (d ^ 2 * H + d * n * (K * H)) := by
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hnd : 1 ≤ n * d := one_le_mul hn hd
  have h1 : K * H * 2 ≤ K * H * (2 * (n * d)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : H * d ≤ H * d ^ 2 := Nat.mul_le_mul_left _ hd2
  nlinarith

/-- **Running time and memory of LSVI-UCB.** Count operations in Cslib's cost monad `TimeM`: one
unit for each addition, subtraction, multiplication, reciprocal, square root and comparison of real
numbers and for each evaluation of the feature map; reading and writing stored numbers, receiving
states and rewards, and bookkeeping are free, and vector operations cost their scalar operations
($2d$ for a dot product of vectors of length $d$, $2d^2$ for a product of a $d \times d$ matrix and
a vector). Let $d = |\iota|$ be the dimension of the features, $n = |A| \ge 1$ the number of
actions, $H$ the horizon, $\lambda \in \mathbb{R}$, $(\beta_k)_k$ bonus multipliers, $\omega$ a
history, $\omega(k, h) = (x^k_h, a^k_h)$, and $K$ a number of episodes, and replay $\omega$ for $K$
episodes with LSVI-UCB with Sherman–Morrison updates of its matrices, started at $\lambda^{-1} I$
(`runT`), whose memory holds $H$ matrices of size $d \times d$, $H$ weight vectors and one record
per episode.

1. The run performs $1 + \sum_{k < K} \sum_{h < H} c(k, h)$ operations, where
   $c(k, h) = k (t_h + 2d) + 2d^2 + n + n e + (n - 1) + u$ is the cost of step $h$ of episode $k$:
   stage $h$ of the backward sweep, with $k$ regression targets of cost
   $t_h = n e + (n - 1) + 1$ each for $h < H - 1$ (the maxima over the actions of the values of
   stage $h + 1$) and $t_{H-1} = 1$, their weighted sum and one matrix-vector product; then the $n$
   evaluations of the feature map at the current state, the $n$ evaluations of the optimistic
   value, of cost $e = 2d^2 + 4d + 4$ each, the $n - 1$ comparisons of the greedy choice and the
   Sherman–Morrison update, of cost $u = 6d^2 + 3d + 2$.
2. If $d \ge 1$, each step costs $c(k, h) \le 25 d^2 n (k + 1)$, so at most $25 d^2 n K$ in the
   episodes $k < K$, and the run costs at most $1 + 25 d^2 n K T$ operations, with $T = KH$ steps.
   The bounds do not involve the states.
3. After $K$ episodes its matrix of stage $h < H$ is the iterate of the recursive least-squares
   (Sherman–Morrison) updates from $\lambda^{-1} I$. If $\lambda > 0$, then this matrix equals
   $(\Lambda^K_h)^{-1}$, for $K \ge 1$ the weights in the memory are those of episode $K - 1$, at
   stage $h < H$ of episode $k < K$ the run chooses the greedy action (`greedy`, the first
   maximizer in a fixed enumeration of the actions) for $Q^k_h$ at $x^k_h$, and a history whose
   actions are the ones it chooses is a run of LSVI-UCB.
4. After $K$ episodes its memory holds $K$ records, which give, at the stages $h < H$ of the
   episodes $\tau < K$, the feature vectors $\phi(x^\tau_h, b)$ of all actions $b$, the actions
   $a^\tau_h$ and the rewards $r_h(x^\tau_h, a^\tau_h)$. Counting one cell per stored real number
   and per stored action ($d^2$ for each of the $H$ matrices, $d$ for each of the $H$ weight
   vectors and $H (n d + 2)$ for each record), the memory takes $H d^2 + H d + K H (n d + 2)$
   cells, at most $3 (d^2 H + d n T)$ if $d \ge 1$.
5. For all initial states $x^k_0 = \mathrm{init}(k)$ and transitions
   $x^k_{h+1} = \mathrm{env}(k, h, x^k_h, a^k_h)$ there is a run of LSVI-UCB (`run`), and for
   $\lambda > 0$ the program chooses its actions.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning
with Linear Function Approximation*, arXiv:1907.05388v2, the remark after Theorem 3.1: the
algorithm stores $\Lambda_h$, $w_h$, the rewards and $\{\phi(x^k_h, a)\}_{a \in A}$, in
$O(d^2 H + d A T)$ space, and with the Sherman–Morrison formula takes $O(d^2 A K)$ time per step,
$O(d^2 A K T)$ in total. -/
theorem runT_spec (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
    (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (runT φ r lam β ω K).time =
        1 + ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h ∧
    (1 ≤ Fintype.card ι →
      (∀ k h, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
        25 * Fintype.card ι ^ 2 * Fintype.card A * (k + 1)) ∧
      (∀ k < K, ∀ h, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
        25 * Fintype.card ι ^ 2 * Fintype.card A * K) ∧
      (runT φ r lam β ω K).time ≤ 1 + 25 * Fintype.card ι ^ 2 * Fintype.card A * K * (K * H)) ∧
    (∀ h : Fin H, (runT φ r lam β ω K).ret.1.invs h =
      (rls (fun τ => (φ (ω τ h)).ofLp) (fun _ => 0) 0 (lam⁻¹ • 1) K).2) ∧
    (0 < lam →
      (∀ h : Fin H, (runT φ r lam β ω K).ret.1.invs h = (gramMatrix φ lam ω K h)⁻¹) ∧
      (0 < K → ∀ h : Fin H, (runT φ r lam β ω K).ret.1.weights h = weight φ r lam β ω (K - 1) h) ∧
      (∀ k < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.2 k h =
        greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) ∧
      ((∀ k < K, ∀ h : Fin H, (ω k h).2 = (runT φ r lam β ω K).ret.2 k h) →
        IsRun φ r lam β ω K)) ∧
    (runT φ r lam β ω K).ret.1.records.length = K ∧
    (∀ τ < K, ∀ h < H, ∀ b, (runT φ r lam β ω K).ret.1.feat τ h b = (φ ((ω τ h).1, b)).ofLp) ∧
    (∀ τ < K, ∀ h < H, (runT φ r lam β ω K).ret.1.act τ h = (ω τ h).2) ∧
    (∀ τ < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.1.rew τ h = r h (ω τ h)) ∧
    (runT φ r lam β ω K).ret.1.cells = H * Fintype.card ι ^ 2 + H * Fintype.card ι +
      K * H * (Fintype.card A * Fintype.card ι + 2) ∧
    (1 ≤ Fintype.card ι → (runT φ r lam β ω K).ret.1.cells ≤
      3 * (Fintype.card ι ^ 2 * H + Fintype.card ι * Fintype.card A * (K * H))) ∧
    ∀ (init : ℕ → S) (env : ℕ → ℕ → S × A → S),
      IsRun φ r lam β (run φ r lam β init env) K ∧ (∀ k, (run φ r lam β init env k 0).1 = init k) ∧
      (∀ k h, (run φ r lam β init env k (h + 1)).1 = env k h (run φ r lam β init env k h)) ∧
      (0 < lam → ∀ k < K, ∀ h : Fin H,
        (runT φ r lam β (run φ r lam β init env) K).ret.2 k h =
          (run φ r lam β init env k h).2) := by
  have hn : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨hlen, hfeat, hact, hrew, hinv, hgreedy, hweights⟩ := runT_ret φ r lam β ω K
  have hcells : (runT φ r lam β ω K).ret.1.cells = H * Fintype.card ι ^ 2 + H * Fintype.card ι +
      K * H * (Fintype.card A * Fintype.card ι + 2) := by
    rw [Store.cells, hlen]
    ring
  refine ⟨runT_time φ r lam β ω K, fun hd => ⟨fun k h => stepCost_le hd hn H k h,
    fun k hk h => (stepCost_le hd hn H k h).trans (Nat.mul_le_mul_left _ hk), ?_⟩, hinv,
    fun hlam => ⟨fun h => (hinv h).trans (rls_snd_eq_gramMatrix_inv φ hlam ω K h _),
      hweights hlam, hgreedy hlam, fun hω k hk h hh b => ?_⟩, hlen, hfeat, hact, hrew, hcells,
    fun hd => hcells ▸ ?_,
    fun init env => ⟨isRun_run φ r lam β init env K, run_init φ r lam β init env,
      run_succ φ r lam β init env, fun hlam k hk h => ?_⟩⟩
  · rw [runT_time]
    have hsum : ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
        ∑ k ∈ range K, ∑ h ∈ range H, 25 * Fintype.card ι ^ 2 * Fintype.card A * K := by
      refine sum_le_sum fun k hk => sum_le_sum fun h _ => (stepCost_le hd hn H k h).trans ?_
      exact Nat.mul_le_mul_left _ (mem_range.1 hk)
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    nlinarith
  · have e : ω k h = ((ω k h).1, greedy fun b => qValue φ r lam β ω k h ((ω k h).1, b)) :=
      Prod.ext rfl ((hω k hk ⟨h, hh⟩).trans (hgreedy hlam k hk ⟨h, hh⟩))
    conv_rhs => rw [e]
    exact le_greedy (fun b => qValue φ r lam β ω k h ((ω k h).1, b)) b
  · have := cells_le hd hn H K
    rw [mul_comm (Fintype.card A) (Fintype.card ι)]
    linarith [this]
  · rw [(runT_ret φ r lam β (run φ r lam β init env) K).2.2.2.2.2.1 hlam k hk h,
      run_eq φ r lam β init env k h]

end Cost

end Cslib.MachineLearning.LSVIUCB
