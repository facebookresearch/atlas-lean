/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Linear Markov decision processes

An episodic Markov decision process `M : EpisodicMDP S A H` has a measurable state space `S`, an
action type `A` and the stages `h : Fin H`. At each stage, each state-action pair `(x, a)` has a
probability measure `M.transition h (x, a)` on `S`, the law of the next state, and a reward
`M.reward h (x, a) ∈ [0, 1]`. Feature maps take values in the Euclidean space
`EuclideanSpace ℝ ι` of a finite type `ι`, of dimension `d = Fintype.card ι`.

* `IsLinearMDP M φ`: `M` is a linear MDP with feature map `φ`. For every stage `h` there are `d`
  signed measures `μ_h^{(i)}` on `S` and a vector `θ_h` with
  `P_h(B | x, a) = ∑ i, φ(x, a)_i μ_h^{(i)}(B)` for every measurable `B` and
  `r_h(x, a) = ⟪φ(x, a), θ_h⟫`, under the normalization `‖φ(x, a)‖ ≤ 1` and
  `max {‖μ_h(S)‖, ‖θ_h‖} ≤ √d`. Stage `h` with given `μ_h` and `θ_h` is
  `M.IsLinearStage φ h μ θ`.
* `IntegratedNormalization μ`: `‖∫ g dμ‖ ≤ √d` for every measurable `g : S → [0, 1]`, where
  `∫ g dμ` is the vector of the integrals of `g` against the signed measures `μ^{(i)}`, Mathlib's
  integral against a vector measure. `exists_isLinearMDP_not_integratedNormalization` gives a
  linear MDP with two states and features in the probability simplex for which no family of
  signed measures that represents its transitions satisfies it: the bound on the total masses does
  not imply it. Conversely, it implies that bound (`IntegratedNormalization.norm_mass_le`) and the
  bound `c √d` for measurable functions with values in `[0, c]`
  (`IntegratedNormalization.norm_integral_le`).
* The properties recorded with the definition in the source:
  - `linear_transition_feature_constraints`: `φ(x, a)ᵀ μ_h(S) = 1` and `φ(x, a)ᵀ μ_h(B) ≥ 0`, so
    the features lie in an affine hyperplane;
  - `isLinearMDP_tabular`: a finite MDP is a linear MDP with the standard basis vectors of
    `ℝ^(S × A)` as features;
  - `exists_isLinearMDP_of_simplex`: features in the probability simplex, with any probability
    measures as `μ_h^{(i)}` and `θ_h ∈ [0, 1]^d`, give linear MDPs. `simplex_reward_mem_Icc`
    explains the bound on `θ_h`: the source's `‖θ_h‖_∞ ≤ 1` allows negative rewards,
    `θ_h ∈ [0, 1]^d` gives rewards in `[0, 1]`, and it is necessary when every standard basis
    vector is a feature;
  - `not_finiteDimensional_span_transition`: the transitions of the linear MDPs with a fixed
    feature map can span an infinite-dimensional space of signed measures.
* `exists_optQ_linear_not_isLinearMDP`: linear realizability of the optimal action values
  `M.optQ`, defined by the Bellman optimality recursion, does not make `M` a linear MDP.

## References

* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, arXiv:1907.05388v2, Section 2, Assumption A, Examples 2.1 and 2.2 and
  Proposition A.1.
* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 and its footnote 2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision

-- An episodic Markov decision process with horizon `H`, a measurable state space `S` and actions
-- `A`. Its stages are `h : Fin H`, the source's stages `1, …, H` shifted to `0, …, H - 1`. At each
-- stage, each state-action pair `(x, a)` has a probability measure `transition h (x, a)` on `S`,
-- the law of the next state, and a deterministic reward `reward h (x, a) ∈ [0, 1]`. Nothing asks
-- the transitions or the rewards to be measurable in `(x, a)`.
structure EpisodicMDP (S A : Type*) [MeasurableSpace S] (H : ℕ) where
  /-- The law `P_h(· | x, a)` of the next state after action `a` in state `x` at stage `h`. -/
  transition : Fin H → S × A → Measure S
  /-- Each `P_h(· | x, a)` is a probability measure. -/
  isProbabilityMeasure_transition : ∀ h xa, IsProbabilityMeasure (transition h xa)
  /-- The reward `r_h(x, a)` of action `a` in state `x` at stage `h`. -/
  reward : Fin H → S × A → ℝ
  /-- Rewards lie in `[0, 1]`. -/
  reward_mem_Icc : ∀ h xa, reward h xa ∈ Icc (0 : ℝ) 1

namespace EpisodicMDP

attribute [instance] isProbabilityMeasure_transition

variable {S A ι : Type*} [MeasurableSpace S] [Fintype ι] {H : ℕ}

-- Stage `h` of `M` is linear in the feature map `φ`, with the signed measures `μ i` and the vector
-- `θ`, within the normalization: `P_h(B | x, a) = ∑ i, φ(x, a)_i μ_i(B)` for every measurable `B`,
-- `r_h(x, a) = ⟪φ(x, a), θ⟫`, and the vector of total masses `(μ_i(S))_i` and `θ` have Euclidean
-- norm at most `√d`, where `d = Fintype.card ι`.
structure IsLinearStage (M : EpisodicMDP S A H) (φ : S × A → EuclideanSpace ℝ ι) (h : Fin H)
    (μ : ι → SignedMeasure S) (θ : EuclideanSpace ℝ ι) : Prop where
  transition_eq : ∀ xa B, MeasurableSet B → (M.transition h xa).real B = ∑ i, φ xa i * μ i B
  reward_eq : ∀ xa, M.reward h xa = ⟪φ xa, θ⟫_ℝ
  norm_mass_le : ‖(WithLp.toLp 2 fun i => μ i univ : EuclideanSpace ℝ ι)‖ ≤ √(Fintype.card ι)
  norm_le : ‖θ‖ ≤ √(Fintype.card ι)

end EpisodicMDP

variable {S A ι : Type*} [MeasurableSpace S] [Fintype ι] {H : ℕ}

/-- **Linear MDP.** Let $M$ be an episodic Markov decision process with a measurable state space
$S$, actions $A$ and stages $h = 0, \dots, H - 1$ (the source's $1, \dots, H$): at each stage, each
state-action pair $(x, a)$ has a transition kernel $\mathbb{P}_h(\cdot \mid x, a)$, a probability
measure on $S$, and a reward $r_h(x, a) \in [0, 1]$. Let $\phi : S \times A \to \mathbb{R}^d$ be a
feature map, where $\mathbb{R}^d$ is the Euclidean space $\mathbb{R}^\iota$ of a finite type
$\iota$ with $d$ elements. Then $M$ is a *linear MDP with feature map* $\phi$ if
$\lVert \phi(x, a) \rVert_2 \le 1$ for all $(x, a)$ and, for every stage $h$, there are $d$ signed
measures $\mu_h = (\mu_h^{(i)})_{i \in \iota}$ on $S$ and a vector $\theta_h \in \mathbb{R}^d$ such
that

$$
\mathbb{P}_h(B \mid x, a) = \langle \phi(x, a), \mu_h(B) \rangle
  = \sum_{i \in \iota} \phi(x, a)_i \, \mu_h^{(i)}(B), \qquad
r_h(x, a) = \langle \phi(x, a), \theta_h \rangle
$$

for all $(x, a)$ and every measurable $B \subseteq S$, and
$\max \{\lVert \mu_h(S) \rVert_2, \lVert \theta_h \rVert_2\} \le \sqrt d$, where
$\mu_h(S) = (\mu_h^{(i)}(S))_{i \in \iota}$ is the vector of total masses. The feature map is a
parameter, while $\mu_h$ and $\theta_h$ are only asserted to exist. Signed measures take real
values, so they are finite. The transitions and rewards need not be measurable in $(x, a)$. The
source takes $A$ finite and $H \ge 1$, which the definition does not use.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the episodic setting) and
Assumption A. -/
def IsLinearMDP (M : EpisodicMDP S A H) (φ : S × A → EuclideanSpace ℝ ι) : Prop :=
  (∀ xa, ‖φ xa‖ ≤ 1) ∧
    ∀ h, ∃ (μ : ι → SignedMeasure S) (θ : EuclideanSpace ℝ ι), M.IsLinearStage φ h μ θ

/-- **Integrated normalization of the signed measures of a linear MDP.** Let
$\mu = (\mu^{(i)})_{i \in \iota}$ be $d$ signed measures on a measurable space $S$, where $\iota$
is a finite type with $d$ elements. They satisfy the *integrated normalization* if

$$
\Big\lVert \int_S g \, d\mu \Big\rVert_2 \le \sqrt d
  \qquad \text{for every measurable } g : S \to [0, 1],
$$

where $\int_S g \, d\mu \in \mathbb{R}^\iota$ is the vector of the integrals
$\int_S g \, d\mu^{(i)}$ of $g$ against the signed measures $\mu^{(i)}$, Mathlib's integral of a
real function against a vector measure. For a linear MDP the condition is asked of its signed
measures $\mu_h$ at every stage $h$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, which normalizes the
second embedding $\mu^\star$ of a low-rank MDP by
$\lVert \int \mu^\star(x) g(x) \, dx \rVert_2 \le \sqrt d$ for every function
$g : \mathcal{X} \to [0, 1]$, and its footnote 2, which refers to the proof of Lemma B.1 of
C. Jin, Z. Yang, Z. Wang and M. I. Jordan, arXiv:1907.05388v2, for this form. -/
def IntegratedNormalization (μ : ι → SignedMeasure S) : Prop :=
  ∀ g : S → ℝ, Measurable g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
    ‖(WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•μ i : EuclideanSpace ℝ ι)‖ ≤ √(Fintype.card ι)

/-! ### Elementary bounds -/

-- A vector of `ℝ^ι` whose coordinates lie in `[-1, 1]` has Euclidean norm at most `√d`.
private theorem norm_toLp_le_sqrt_card (v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ≤ √(Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι) i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Real.norm_eq_abs]
        have := hv i
        nlinarith [abs_nonneg (v i)]
    _ = Fintype.card ι := by simp

-- The total variation of a signed measure is a finite measure.
private theorem isFiniteMeasure_variation (μ : SignedMeasure S) :
    IsFiniteMeasure (VectorMeasure.variation μ) := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

-- The integral of the constant `1` against a signed measure is its total mass.
private theorem integral_one_signedMeasure (μ : SignedMeasure S) :
    ∫ᵛ _x, (1 : ℝ) ∂<•μ = μ univ := by
  have := isFiniteMeasure_variation μ
  simp [VectorMeasure.integral_const]

/-! ### The integrated normalization -/

namespace IntegratedNormalization

-- The integrated normalization, applied to `g = 1`, bounds the vector of total masses by `√d`.
theorem norm_mass_le {μ : ι → SignedMeasure S} (hμ : IntegratedNormalization μ) :
    ‖(WithLp.toLp 2 fun i => μ i univ : EuclideanSpace ℝ ι)‖ ≤ √(Fintype.card ι) := by
  have := hμ (fun _ => 1) measurable_const fun _ => ⟨zero_le_one, le_rfl⟩
  simpa [integral_one_signedMeasure] using this

-- For a measurable `V` with values in `[0, c]`, the integrated normalization applied to `V / c`
-- gives `‖∫ V dμ‖ ≤ c √d`: for `0 ≤ V ≤ H`, the bound `H √d` behind the bounds on the weights of
-- value functions.
theorem norm_integral_le {μ : ι → SignedMeasure S} (hμ : IntegratedNormalization μ) {c : ℝ}
    (hc : 0 ≤ c) {V : S → ℝ} (hV : Measurable V) (hVc : ∀ x, V x ∈ Icc 0 c) :
    ‖(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι)‖ ≤ c * √(Fintype.card ι) := by
  rcases hc.eq_or_lt with rfl | hc
  · have hV0 : ∀ x, V x = 0 := fun x => le_antisymm (hVc x).2 (hVc x).1
    have h0 : (WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι) = 0 := by
      ext i
      simp [hV0]
    simp [h0]
  have hg := hμ (fun x => c⁻¹ * V x) (hV.const_mul _) fun x =>
    ⟨mul_nonneg (inv_nonneg.2 hc.le) (hVc x).1,
      (inv_mul_le_one₀ hc).2 (hVc x).2⟩
  have hsplit : (WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι) =
      c • (WithLp.toLp 2 fun i => ∫ᵛ x, c⁻¹ * V x ∂<•μ i : EuclideanSpace ℝ ι) := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (fun x => c⁻¹ * V x) = fun x => c⁻¹ • V x from rfl,
      VectorMeasure.integral_fun_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hsplit, norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left hg hc.le

end IntegratedNormalization

-- Probability measures, as signed measures, satisfy the integrated normalization: each integral
-- of a function with values in `[0, 1]` lies in `[0, 1]`.
theorem integratedNormalization_of_isProbabilityMeasure (ν : ι → Measure S)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IntegratedNormalization fun i => (ν i).toSignedMeasure := by
  intro g _ hg
  refine norm_toLp_le_sqrt_card _ fun i => ?_
  rw [VectorMeasure.integral_toSignedMeasure, ← Real.norm_eq_abs]
  calc ‖∫ x, g x ∂ν i‖ ≤ 1 * (ν i).real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hg x).1]; exact (hg x).2)
    _ = 1 := by simp

-- The inner product of `ℝ^ι` as a sum of coordinate products.
private theorem inner_eq_sum (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-! ### Properties recorded with the definition -/

/-- **The features of a linear MDP lie in an affine hyperplane.** Let
$\mathbb{P}_h(\cdot \mid x, a)$ be the transition kernels at stage $h$ of an episodic Markov
decision process with a measurable state space $S$ and actions $A$, each a probability measure on
$S$. Let $\phi : S \times A \to \mathbb{R}^d$ and $d$ signed measures
$\mu_h = (\mu_h^{(i)})_{i \in \iota}$ on $S$ satisfy
$\mathbb{P}_h(B \mid x, a) = \phi(x, a)^{\mathsf T} \mu_h(B)$, that is,
$\mathbb{P}_h(B \mid x, a) = \sum_i \phi(x, a)_i \, \mu_h^{(i)}(B)$, for all $(x, a)$ and every
measurable $B \subseteq S$, as in a linear MDP. Then, for all $(x, a)$,

$$
\phi(x, a)^{\mathsf T} \mu_h(S) = 1, \qquad
\phi(x, a)^{\mathsf T} \mu_h(B) \ge 0 \quad \text{for every measurable } B \subseteq S .
$$

If $S$ and $A$ are nonempty, the vector of total masses $\mu_h(S)$ is not $0$, so the image of
$\phi$ lies in the affine hyperplane $\{\psi \in \mathbb{R}^d : \psi^{\mathsf T} \mu_h(S) = 1\}$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition A.1 and the remark after it. -/
theorem linear_transition_feature_constraints (M : EpisodicMDP S A H)
    (φ : S × A → EuclideanSpace ℝ ι) (h : Fin H) (μ : ι → SignedMeasure S)
    (hP : ∀ xa B, MeasurableSet B → (M.transition h xa).real B = ∑ i, φ xa i * μ i B) :
    (∀ xa, ∑ i, φ xa i * μ i univ = 1) ∧
      (∀ xa B, MeasurableSet B → 0 ≤ ∑ i, φ xa i * μ i B) ∧
      (Nonempty (S × A) → (fun i => μ i univ) ≠ 0) := by
  have h1 : ∀ xa, ∑ i, φ xa i * μ i univ = 1 := fun xa => by
    rw [← hP xa univ MeasurableSet.univ, probReal_univ]
  refine ⟨h1, fun xa B hB => hP xa B hB ▸ measureReal_nonneg, fun ⟨xa⟩ h0 => ?_⟩
  have := h1 xa
  simp only [show ∀ i, μ i univ = 0 from fun i => congrFun h0 i, mul_zero,
    Finset.sum_const_zero] at this
  exact zero_ne_one this

/-- **Tabular MDPs are linear MDPs.** Let $M$ be an episodic Markov decision process with finitely
many states and actions, with any σ-algebra on the states, transition kernels
$\mathbb{P}_h(\cdot \mid x, a)$ and rewards $r_h(x, a) \in [0, 1]$. Then $M$ is a linear MDP with
$d = |S||A|$ and the feature map $\phi(x, a) = e_{(x, a)}$, the standard basis vector of
$\mathbb{R}^{S \times A}$ at the pair $(x, a)$. At every stage $h$, the signed measures
$\mu_h^{(x, a)} = \mathbb{P}_h(\cdot \mid x, a)$ and the vector
$\theta_h = (r_h(x, a))_{(x, a) \in S \times A}$ represent its transitions and rewards within the
normalization.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Example 2.1. -/
theorem isLinearMDP_tabular [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : EpisodicMDP S A H) :
    Fintype.card (S × A) = Fintype.card S * Fintype.card A ∧
      IsLinearMDP M (fun xa => EuclideanSpace.single xa 1) ∧
      ∀ h, M.IsLinearStage (fun xa => EuclideanSpace.single xa 1) h
        (fun xa => (M.transition h xa).toSignedMeasure)
        (WithLp.toLp 2 fun xa => M.reward h xa) := by
  have hstage : ∀ h, M.IsLinearStage (fun xa => EuclideanSpace.single xa 1) h
      (fun xa => (M.transition h xa).toSignedMeasure) (WithLp.toLp 2 fun xa => M.reward h xa) :=
    fun h => {
      transition_eq := fun xa B hB => by
        simp [PiLp.single_apply, Measure.toSignedMeasure_apply_measurable hB]
      reward_eq := fun xa => by simp [EuclideanSpace.inner_single_left]
      norm_mass_le := norm_toLp_le_sqrt_card _ fun xa => by
        rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ, abs_one]
      norm_le := norm_toLp_le_sqrt_card _ fun xa => abs_le.2
        ⟨by linarith [(M.reward_mem_Icc h xa).1], (M.reward_mem_Icc h xa).2⟩ }
  exact ⟨Fintype.card_prod S A, ⟨fun xa => by simp, fun h => ⟨_, _, hstage h⟩⟩, hstage⟩

-- Rewards from features in the probability simplex: `θ ∈ [0, 1]^d` gives `⟪ψ, θ⟫ ∈ [0, 1]`.
private theorem inner_mem_Icc_of_simplex {ψ θ : EuclideanSpace ℝ ι}
    (hψ : (∀ i, 0 ≤ ψ i) ∧ ∑ i, ψ i = 1) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ⟪ψ, θ⟫_ℝ ∈ Icc (0 : ℝ) 1 := by
  rw [inner_eq_sum]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hψ.1 i) (hθ i).1, ?_⟩
  calc ∑ i, ψ i * θ i ≤ ∑ i, ψ i := Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right (hψ.1 i) (hθ i).2
    _ = 1 := hψ.2

/-- **Features in the probability simplex give linear MDPs.** Let $S$ be a measurable space, $A$ a
type, $\iota$ a finite type with $d$ elements and $\phi : S \times A \to \mathbb{R}^\iota$ a
feature map whose values lie in the probability simplex
$\{\psi : \psi_i \ge 0, \ \sum_i \psi_i = 1\}$. For each stage $h = 0, \dots, H - 1$ let
$\nu_h^{(i)}$, $i \in \iota$, be arbitrary probability measures on $S$ and let
$\theta_h \in [0, 1]^d$. Then the transition kernels
$\mathbb{P}_h(\cdot \mid x, a) = \sum_i \phi(x, a)_i \, \nu_h^{(i)}$ and the rewards
$r_h(x, a) = \langle \phi(x, a), \theta_h \rangle$ define an episodic Markov decision process,
with probability measures as transitions and rewards in $[0, 1]$, which is a linear MDP with
feature map $\phi$, with the signed measures $\mu_h^{(i)} = \nu_h^{(i)}$ and the vectors
$\theta_h$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Example 2.2, which takes any $\theta_h$ with
$\lVert \theta_h \rVert_\infty \le 1$; such a $\theta_h$ can give negative rewards. -/
theorem exists_isLinearMDP_of_simplex (φ : S × A → EuclideanSpace ℝ ι)
    (hφ : ∀ xa, (∀ i, 0 ≤ φ xa i) ∧ ∑ i, φ xa i = 1) (ν : Fin H → ι → Measure S)
    [∀ h i, IsProbabilityMeasure (ν h i)] (θ : Fin H → EuclideanSpace ℝ ι)
    (hθ : ∀ h i, θ h i ∈ Icc (0 : ℝ) 1) :
    ∃ M : EpisodicMDP S A H,
      (∀ h xa, M.transition h xa = ∑ i, ENNReal.ofReal (φ xa i) • ν h i) ∧
      (∀ h xa, M.reward h xa = ⟪φ xa, θ h⟫_ℝ) ∧ IsLinearMDP M φ ∧
      ∀ h, M.IsLinearStage φ h (fun i => (ν h i).toSignedMeasure) (θ h) := by
  have hreal : ∀ h xa B, (∑ i, ENNReal.ofReal (φ xa i) • ν h i).real B =
      ∑ i, φ xa i * (ν h i).real B := fun h xa B => by
    simp only [measureReal_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hφ xa).1 i)]
  let M : EpisodicMDP S A H :=
    { transition := fun h xa => ∑ i, ENNReal.ofReal (φ xa i) • ν h i
      isProbabilityMeasure_transition := fun h xa => ⟨by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, measure_univ,
          mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hφ xa).1 i, (hφ xa).2,
          ENNReal.ofReal_one]⟩
      reward := fun h xa => ⟪φ xa, θ h⟫_ℝ
      reward_mem_Icc := fun h xa => inner_mem_Icc_of_simplex (hφ xa) (hθ h) }
  have hstage : ∀ h, M.IsLinearStage φ h (fun i => (ν h i).toSignedMeasure) (θ h) := fun h =>
    { transition_eq := fun xa B hB => by
        simp only [M, hreal, Measure.toSignedMeasure_apply_measurable hB]
      reward_eq := fun xa => rfl
      norm_mass_le := norm_toLp_le_sqrt_card _ fun i => by
        rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ, abs_one]
      norm_le := norm_toLp_le_sqrt_card _ fun i => abs_le.2
        ⟨by linarith [(hθ h i).1], (hθ h i).2⟩ }
  have hnorm : ∀ xa, ‖φ xa‖ ≤ 1 := fun xa => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    calc ∑ i, ‖φ xa i‖ ^ 2 ≤ ∑ i, φ xa i := Finset.sum_le_sum fun i _ => by
          have h0 := (hφ xa).1 i
          have h1 : φ xa i ≤ 1 := (hφ xa).2 ▸ Finset.single_le_sum (fun j _ => (hφ xa).1 j)
            (Finset.mem_univ i)
          rw [Real.norm_of_nonneg h0]
          nlinarith
      _ = 1 := (hφ xa).2
  exact ⟨M, fun _ _ => rfl, fun _ _ => rfl, ⟨hnorm, fun h => ⟨_, _, hstage h⟩⟩, hstage⟩

-- Rewards from features in the probability simplex. The bound `‖θ‖_∞ ≤ 1` of the source allows
-- negative rewards: `θ = -(1, …, 1)` gives the reward `-1` at every pair. A vector `θ ∈ [0, 1]^d`
-- gives rewards in `[0, 1]`, and it must lie in `[0, 1]^d` for the rewards to lie in `[0, 1]` when
-- every standard basis vector `e_i` is a feature, in particular when every point of the simplex is.
omit [MeasurableSpace S] in
theorem simplex_reward_mem_Icc [DecidableEq ι] (φ : S × A → EuclideanSpace ℝ ι)
    (hφ : ∀ xa, (∀ i, 0 ≤ φ xa i) ∧ ∑ i, φ xa i = 1) :
    (∃ θ : EuclideanSpace ℝ ι, (∀ i, |θ i| ≤ 1) ∧ ∀ xa, ⟪φ xa, θ⟫_ℝ = -1) ∧
      (∀ θ : EuclideanSpace ℝ ι, (∀ i, θ i ∈ Icc (0 : ℝ) 1) →
        ∀ xa, ⟪φ xa, θ⟫_ℝ ∈ Icc (0 : ℝ) 1) ∧
      ((∀ i, ∃ xa, φ xa = EuclideanSpace.single i 1) → ∀ θ : EuclideanSpace ℝ ι,
        (∀ xa, ⟪φ xa, θ⟫_ℝ ∈ Icc (0 : ℝ) 1) ↔ ∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧
      ((∀ ψ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ ψ i) → ∑ i, ψ i = 1 → ∃ xa, φ xa = ψ) →
        ∀ θ : EuclideanSpace ℝ ι,
          (∀ xa, ⟪φ xa, θ⟫_ℝ ∈ Icc (0 : ℝ) 1) ↔ ∀ i, θ i ∈ Icc (0 : ℝ) 1) := by
  have hsuff : ∀ θ : EuclideanSpace ℝ ι, (∀ i, θ i ∈ Icc (0 : ℝ) 1) →
      ∀ xa, ⟪φ xa, θ⟫_ℝ ∈ Icc (0 : ℝ) 1 := fun θ hθ xa => inner_mem_Icc_of_simplex (hφ xa) hθ
  have hvert : (∀ i, ∃ xa, φ xa = EuclideanSpace.single i 1) → ∀ θ : EuclideanSpace ℝ ι,
      (∀ xa, ⟪φ xa, θ⟫_ℝ ∈ Icc (0 : ℝ) 1) ↔ ∀ i, θ i ∈ Icc (0 : ℝ) 1 := fun hv θ =>
    ⟨fun h i => by
      obtain ⟨xa, hxa⟩ := hv i
      simpa [hxa, EuclideanSpace.inner_single_left] using h xa, hsuff θ⟩
  refine ⟨⟨WithLp.toLp 2 fun _ => -1, fun i => by simp, fun xa => ?_⟩, hsuff, hvert,
    fun hall => hvert fun i => hall _ (fun j => ?_) ?_⟩
  · simp [inner_eq_sum, (hφ xa).2]
  · simp [PiLp.single_apply, apply_ite]
  · simp [PiLp.single_apply]

/-! ### The integrated normalization is a separate condition -/

-- The integrated normalization does not follow from the bound on the total masses. Take two
-- states, one action, horizon `1`, the transitions `P(· | b) = δ_b` that keep the state, zero
-- rewards and the features `(3/5, 2/5)` and `(2/5, 3/5)` of the two states, in the probability
-- simplex. With `μ^{(1)} = 3 δ_false - 2 δ_true`, `μ^{(2)} = 3 δ_true - 2 δ_false` and `θ = 0` this
-- is a linear MDP, with total masses `(1, 1)` of norm `√2 = √d`. The features span `ℝ²`, so every
-- family of signed measures that represents the transitions has `μ^{(1)}({false}) = 3` and
-- `μ^{(2)}({false}) = -2`, and the indicator of `{false}` has integrals of norm `√13 > √2`.
theorem exists_isLinearMDP_not_integratedNormalization :
    ∃ (M : EpisodicMDP Bool Unit 1) (φ : Bool × Unit → EuclideanSpace ℝ (Fin 2)),
      IsLinearMDP M φ ∧ ∀ (h : Fin 1) (μ : Fin 2 → SignedMeasure Bool),
        (∀ xa B, MeasurableSet B → (M.transition h xa).real B = ∑ i, φ xa i * μ i B) →
          ¬ IntegratedNormalization μ := by
  let M : EpisodicMDP Bool Unit 1 :=
    { transition := fun _ xa => Measure.dirac xa.1
      isProbabilityMeasure_transition := fun _ _ => inferInstance
      reward := fun _ _ => 0
      reward_mem_Icc := fun _ _ => ⟨le_rfl, zero_le_one⟩ }
  let φ : Bool × Unit → EuclideanSpace ℝ (Fin 2) := fun xa =>
    if xa.1 then WithLp.toLp 2 ![2 / 5, 3 / 5] else WithLp.toLp 2 ![3 / 5, 2 / 5]
  let δ : Bool → SignedMeasure Bool := fun b => (Measure.dirac b).toSignedMeasure
  let μ : Fin 2 → SignedMeasure Bool := ![(3 : ℝ) • δ false - (2 : ℝ) • δ true,
    (3 : ℝ) • δ true - (2 : ℝ) • δ false]
  have hδ : ∀ b B, MeasurableSet B → δ b B = (Measure.dirac b).real B := fun b B hB =>
    Measure.toSignedMeasure_apply_measurable hB
  have hδu : ∀ b, δ b univ = 1 := fun b => by rw [hδ b univ MeasurableSet.univ, probReal_univ]
  refine ⟨M, φ, ⟨fun xa => ?_, fun h => ⟨μ, 0, ?_⟩⟩, fun h μ' hP hμ' => ?_⟩
  · rcases xa with ⟨_ | _, _⟩ <;>
      simp [φ, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num
  · refine ⟨fun xa B hB => ?_, fun xa => by simp [M], ?_, by simp⟩
    · rcases xa with ⟨_ | _, _⟩ <;>
        simp [M, φ, μ, Fin.sum_univ_two, sub_apply, smul_apply, hδ _ B hB] <;> ring
    · refine norm_toLp_le_sqrt_card _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
        simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_apply, smul_apply,
          smul_eq_mul, hδu] <;> norm_num
  · -- Every representing family has `μ'^{(1)}({false}) = 3` and `μ'^{(2)}({false}) = -2`.
    have hf := hP (false, ()) {false} (measurableSet_singleton false)
    have ht := hP (true, ()) {false} (measurableSet_singleton false)
    simp only [M, φ, Fin.sum_univ_two, Measure.dirac_real_apply_of_mem (mem_singleton false)]
      at hf ht
    simp only [Bool.false_eq_true, ↓reduceIte, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hf ht
    rw [Measure.dirac_real_apply, indicator_of_notMem (by simp)] at ht
    have h0 : μ' 0 {false} = 3 := by linarith
    have h1 : μ' 1 {false} = -2 := by linarith
    -- The indicator of `{false}` violates the integrated normalization.
    have hg := hμ' (({false} : Set Bool).indicator fun _ => 1)
      (measurable_const.indicator (measurableSet_singleton false)) fun x => by
        by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]
    have hint : ∀ i, ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂<•μ' i =
        μ' i {false} := fun i => by
      rw [VectorMeasure.integral_indicator (measurableSet_singleton false),
        VectorMeasure.setIntegral_const]
      simp
    simp only [hint, EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, Fintype.card_fin] at hg
    rw [Real.sqrt_le_sqrt_iff (by norm_num)] at hg
    norm_num at hg

/-! ### Infinitely many degrees of freedom -/

-- The Dirac measures of the points of a space with measurable singletons are linearly
-- independent signed measures.
private theorem linearIndependent_dirac [MeasurableSingletonClass S] :
    LinearIndependent ℝ fun x : S => (Measure.dirac x).toSignedMeasure := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun σ : SignedMeasure S => σ {i}) hg
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton i),
    Measure.dirac_real_apply, FunLike.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun hi' => absurd hi hi')] at h
  simpa using h

/-- **The transitions of a linear MDP can have infinitely many degrees of freedom.** Let $S$ be an
infinite measurable space in which singletons are measurable, $A$ a nonempty type, $H \ge 1$, and
take $d = 1$ with the constant feature map $\phi(x, a) = 1$. For every $y \in S$, the episodic
Markov decision process that moves to $y$ from every state at every stage, with zero rewards, is a
linear MDP with feature map $\phi$ (with $\mu_h = \delta_y$). The Dirac measures $\delta_y$,
$y \in S$, are linearly independent, so the transition kernels $\mathbb{P}_h(\cdot \mid x, a)$ of
the linear MDPs with feature map $\phi$, read as signed measures, span an infinite-dimensional real
vector space: no finite number of parameters, entering linearly, describes them, although $\phi$ is
fixed and $d = 1$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Section 2.1, the remark after Assumption A that
the transition model of a linear MDP can still have infinite degrees of freedom since the measures
$\mu_h$ are unknown. -/
theorem not_finiteDimensional_span_transition [Infinite S] [MeasurableSingletonClass S]
    [Nonempty A] [NeZero H] :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ {σ : SignedMeasure S | ∃ M : EpisodicMDP S A H,
      IsLinearMDP M (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
        ∃ h xa, σ = (M.transition h xa).toSignedMeasure}) := by
  intro hfin
  set T : Set (SignedMeasure S) := {σ | ∃ M : EpisodicMDP S A H,
    IsLinearMDP M (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ∃ h xa, σ = (M.transition h xa).toSignedMeasure}
  have hmem : ∀ y : S, (Measure.dirac y).toSignedMeasure ∈ Submodule.span ℝ T := fun y => by
    refine Submodule.subset_span ⟨
      { transition := fun _ _ => Measure.dirac y
        isProbabilityMeasure_transition := fun _ _ => inferInstance
        reward := fun _ _ => 0
        reward_mem_Icc := fun _ _ => ⟨le_rfl, zero_le_one⟩ },
      ⟨fun _ => by simp, fun h => ⟨fun _ => (Measure.dirac y).toSignedMeasure, 0,
        ⟨fun xa B hB => by simp [Measure.toSignedMeasure_apply_measurable hB], fun xa => by simp,
          norm_toLp_le_sqrt_card _ fun i => by
            simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ], by simp⟩⟩⟩,
      0, (y, Classical.arbitrary A), rfl⟩
  have hli : LinearIndependent ℝ fun y : S => (⟨_, hmem y⟩ : Submodule.span ℝ T) :=
    LinearIndependent.of_comp (Submodule.span ℝ T).subtype linearIndependent_dirac
  exact @not_finite S _ hli.finite

/-! ### Linear realizability of the optimal action values -/

namespace EpisodicMDP

variable [Fintype A] [Nonempty A]

-- The optimal values `V*_h : S → ℝ`, `h = 0, …, H`, by the Bellman optimality recursion:
-- `V*_H = 0` and `V*_h(x) = max_a (r_h(x, a) + ∫ V*_{h+1} dP_h(· | x, a))`, the integral being the
-- Bochner integral, `0` for a function that is not integrable.
noncomputable def optValue (M : EpisodicMDP S A H) : Fin (H + 1) → S → ℝ :=
  Fin.reverseInduction (motive := fun _ => S → ℝ) (fun _ => 0) fun h V x =>
    Finset.univ.sup' Finset.univ_nonempty fun a =>
      M.reward h (x, a) + ∫ y, V y ∂M.transition h (x, a)

-- The optimal action values `Q*_h(x, a) = r_h(x, a) + ∫ V*_{h+1} dP_h(· | x, a)`.
noncomputable def optQ (M : EpisodicMDP S A H) (h : Fin H) (xa : S × A) : ℝ :=
  M.reward h xa + ∫ y, M.optValue h.succ y ∂M.transition h xa

theorem optValue_last (M : EpisodicMDP S A H) : M.optValue (Fin.last H) = 0 := by
  simp [optValue]
  rfl

-- `V*_h(x) = max_a Q*_h(x, a)`.
theorem optValue_castSucc (M : EpisodicMDP S A H) (h : Fin H) (x : S) :
    M.optValue h.castSucc x = Finset.univ.sup' Finset.univ_nonempty fun a => M.optQ h (x, a) := by
  simp [optValue, optQ]

end EpisodicMDP

-- Linear realizability of the optimal action values does not make an MDP a linear MDP. Take one
-- state, two actions, horizon `1`, zero rewards and the features `1` and `0` of the two actions.
-- The optimal action values are `0 = ⟪φ, 0⟫`, but the transition after the action of feature `0`
-- is a probability measure, which no `⟪0, μ(·)⟫ = 0` represents.
theorem exists_optQ_linear_not_isLinearMDP :
    ∃ (M : EpisodicMDP Unit Bool 1) (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)),
      (∀ xa, ‖φ xa‖ ≤ 1) ∧
      (∀ h, ∃ θ : EuclideanSpace ℝ (Fin 1), ∀ xa, M.optQ h xa = ⟪φ xa, θ⟫_ℝ) ∧
      (∀ μ : Fin 1 → SignedMeasure Unit, ¬ ∀ xa B, MeasurableSet B →
        (M.transition 0 xa).real B = ∑ i, φ xa i * μ i B) ∧
      ¬ IsLinearMDP M φ := by
  let M : EpisodicMDP Unit Bool 1 :=
    { transition := fun _ _ => Measure.dirac ()
      isProbabilityMeasure_transition := fun _ _ => inferInstance
      reward := fun _ _ => 0
      reward_mem_Icc := fun _ _ => ⟨le_rfl, zero_le_one⟩ }
  let φ : Unit × Bool → EuclideanSpace ℝ (Fin 1) := fun xa =>
    if xa.2 then EuclideanSpace.single 0 1 else 0
  have hlin : ∀ μ : Fin 1 → SignedMeasure Unit, ¬ ∀ xa B, MeasurableSet B →
      (M.transition 0 xa).real B = ∑ i, φ xa i * μ i B := fun μ hP => by
    have := hP ((), false) univ MeasurableSet.univ
    simp [M, φ] at this
  refine ⟨M, φ, fun xa => ?_, fun h => ⟨0, fun xa => ?_⟩, hlin,
    fun hL => ?_⟩
  · rcases xa with ⟨_, _ | _⟩ <;> simp [φ]
  · have hh : h.succ = Fin.last 1 := by fin_cases h; rfl
    rw [EpisodicMDP.optQ, hh, EpisodicMDP.optValue_last]
    simp [M]
  · obtain ⟨μ, θ, hst⟩ := hL.2 0
    exact hlin μ hst.transition_eq

end Cslib.Algorithms.Lean.MarkovDecision
