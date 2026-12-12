/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Linear Markov decision processes

An episodic Markov decision process with horizon `H`, a measurable state space `S` and a
measurable action space `A` is given by its transition kernels
`P : Fin H → ProbabilityTheory.Kernel (S × A) S` and its rewards `r : Fin H → S × A → ℝ`: at each
stage `h`, each state-action pair `(x, a)` has the law `P h (x, a)` of the next state, a
probability measure on `S` that depends measurably on `(x, a)`, and the reward
`r h (x, a) ∈ [0, 1]`, measurable in `(x, a)`. Feature maps take values in the Euclidean space
`EuclideanSpace ℝ ι` of a finite type `ι`, of dimension `d = Fintype.card ι`.

## Main definitions

* `IsLinearMDP P r φ`: `(P, r)` is an episodic MDP, with Markov kernels and measurable rewards in
  `[0, 1]`, that is a linear MDP with feature map `φ`. For every stage `h` there are `d` signed
  measures `μ_h^{(i)}` on `S` and a vector `θ_h` with
  `P_h(B | x, a) = ∑ i, φ(x, a)_i μ_h^{(i)}(B)` for every measurable `B` and
  `r_h(x, a) = ⟪φ(x, a), θ_h⟫`, under the normalization `‖φ(x, a)‖ ≤ 1` and
  `max {‖μ_h(S)‖, ‖θ_h‖} ≤ √d`. Stage `h` with given `μ_h` and `θ_h` is
  `IsLinearMDPStage (P h) (r h) φ μ θ`.
* `IntegratedNormalization μ`: `‖∫ g dμ‖ ≤ √d` for every measurable `g : S → [0, 1]`, where
  `∫ g dμ` is the vector of the integrals of `g` against the signed measures `μ^{(i)}`, Mathlib's
  integral against a vector measure.

## Main results

* `exists_isLinearMDP_not_integratedNormalization`: the bound on the total masses does not imply
  the integrated normalization. Some linear MDP with two states and features in the probability
  simplex has no family of signed measures that represents its transitions and satisfies it.
* The properties recorded with the definition in the source:
  - `linear_transition_feature_constraints`: `φ(x, a)ᵀ μ_h(S) = 1` and `φ(x, a)ᵀ μ_h(B) ≥ 0`, so
    the features lie in an affine hyperplane;
  - `isLinearMDP_tabular`: a finite MDP is a linear MDP with the standard basis vectors of
    `ℝ^(S × A)` as features;
  - `isLinearMDP_of_simplex`: measurable features in the probability simplex, with any
    probability measures as `μ_h^{(i)}` and any `θ_h` with `‖θ_h‖ ≤ √d` whose rewards lie in
    `[0, 1]`, give linear MDPs;
  - `simplex_reward_mem_Icc`: for such features, the source's `‖θ_h‖_∞ ≤ 1` allows negative
    rewards, `θ_h ∈ [0, 1]^d` gives rewards in `[0, 1]`, and it is necessary when every standard
    basis vector is a feature;
  - `not_finiteDimensional_span_transition`: the transitions of the linear MDPs with a fixed
    feature map can span an infinite-dimensional space of signed measures.
* `exists_optimal_qValue_linear_not_isLinearMDP`: linear realizability of the optimal action
  values does not make a process a linear MDP.

## Implementation notes

* The transition kernels are Mathlib kernels, `ProbabilityTheory.Kernel (S × A) S`, measurable
  maps into the measures on `S` for the product σ-algebra on `S × A`; for a finite action set with
  every subset measurable, this asks that each `x ↦ P h (x, a)` be measurable. `IsLinearMDP` asks
  each `P h (x, a)` to be a probability measure, which makes `P h` a Markov kernel
  (`IsLinearMDP.isMarkovKernel`), and each reward `r h` to be measurable. No measurability of the
  feature map is asked; `isLinearMDP_of_simplex` asks it of its features to build the kernels.
* The integrated normalization implies the bound on the total masses
  (`IntegratedNormalization.norm_mass_le`) and the bound `c √d` for measurable functions with
  values in `[0, c]` (`IntegratedNormalization.norm_integral_le`); probability measures satisfy
  it (`integratedNormalization_of_isProbabilityMeasure`).
* `exists_optimal_qValue_linear_not_isLinearMDP` reads the witness of part 2 of
  `bellman_closure_forces_linear_transitions` (`CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure`),
  whose kernels are probability mass functions on one state and whose optimal action values are
  the finite-horizon ones of `CSLibExt.Algorithms.Lean.MDP.FiniteHorizon`, as a process whose
  transition kernel is the Mathlib kernel of these laws (`Kernel.ofFunOfCountable`).
  `exists_pmf_linear_of_transition_eq` turns signed measures `μ_i` that represent kernels given by
  probability mass functions into the vectors `(μ_i({x'}))_i` of `LinearBellmanClosure`, which do
  not exist for that witness.

## References

* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, arXiv:1907.05388v2, Section 2, Assumption A, Examples 2.1 and 2.2 and
  Proposition A.1.
* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 and its footnote 2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A ι : Type*} [MeasurableSpace S] [Fintype ι] {H : ℕ}

-- One stage of an episodic MDP, with transition kernel `P` and reward `r`, is linear in the
-- feature map `φ` with the signed measures `μ i` and the vector `θ`, within the normalization:
-- `P(B | x, a) = ∑ i, φ(x, a)_i μ_i(B)` for every measurable `B`, `r(x, a) = ⟪φ(x, a), θ⟫`, and
-- the vector of total masses `(μ_i(S))_i` and `θ` have Euclidean norm at most `√d`, where
-- `d = Fintype.card ι`.
structure IsLinearMDPStage (P : S × A → Measure S) (r : S × A → ℝ)
    (φ : S × A → EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S) (θ : EuclideanSpace ℝ ι) :
    Prop where
  transition_eq : ∀ xa B, MeasurableSet B → (P xa).real B = ∑ i, φ xa i * μ i B
  reward_eq : ∀ xa, r xa = ⟪φ xa, θ⟫_ℝ
  norm_mass_le : ‖(WithLp.toLp 2 fun i => μ i univ : EuclideanSpace ℝ ι)‖ ≤ √(Fintype.card ι)
  norm_le : ‖θ‖ ≤ √(Fintype.card ι)

/-- **Linear Markov decision process with a feature map.** Consider a decision process with a
measurable state space $S$, a measurable action space $A$ and stages $h = 0, \dots, H - 1$ (the
source's $1, \dots, H$), given for each stage $h$ by a transition kernel $\mathbb{P}_h$ from
$S \times A$ to $S$, that is, a measurable map $(x, a) \mapsto \mathbb{P}_h(\cdot \mid x, a)$ into
the measures on $S$, where $S \times A$ carries the product σ-algebra, and by a reward
$r_h : S \times A \to \mathbb{R}$. Let $\phi : S \times A \to \mathbb{R}^d$ be a feature map, where
$\mathbb{R}^d$ is the Euclidean space $\mathbb{R}^\iota$ of a finite type $\iota$ with $d$
elements. The process is a *linear MDP with feature map* $\phi$ if it is an episodic Markov
decision process, that is, every $\mathbb{P}_h(\cdot \mid x, a)$ is a probability measure and every
$r_h$ is measurable with values in $[0, 1]$, if $\lVert \phi(x, a) \rVert_2 \le 1$ for all
$(x, a)$, and if, for every stage $h$, there are $d$ signed measures
$\mu_h = (\mu_h^{(i)})_{i \in \iota}$ on $S$ and a vector $\theta_h \in \mathbb{R}^d$ such that

$$
\mathbb{P}_h(B \mid x, a) = \langle \phi(x, a), \mu_h(B) \rangle
  = \sum_{i \in \iota} \phi(x, a)_i \, \mu_h^{(i)}(B), \qquad
r_h(x, a) = \langle \phi(x, a), \theta_h \rangle
$$

for all $(x, a)$ and every measurable $B \subseteq S$, and
$\max \{\lVert \mu_h(S) \rVert_2, \lVert \theta_h \rVert_2\} \le \sqrt d$, where
$\mu_h(S) = (\mu_h^{(i)}(S))_{i \in \iota}$ is the vector of total masses. The feature map is a
parameter, while $\mu_h$ and $\theta_h$ are only asserted to exist; no measurability of $\phi$ is
asked. Signed measures take real values, so they are finite. The source takes $A$ finite and
$H \ge 1$, which the definition does not use.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Section 2 (the episodic setting, with the
transition kernels $\mathbb{P}_h$) and Assumption A; the source does not state that the rewards are
measurable. -/
def IsLinearMDP [MeasurableSpace A] (P : Fin H → Kernel (S × A) S) (r : Fin H → S × A → ℝ)
    (φ : S × A → EuclideanSpace ℝ ι) : Prop :=
  (∀ h xa, IsProbabilityMeasure (P h xa)) ∧ (∀ h, Measurable (r h)) ∧
    (∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) ∧ (∀ xa, ‖φ xa‖ ≤ 1) ∧
    ∀ h, ∃ (μ : ι → SignedMeasure S) (θ : EuclideanSpace ℝ ι), IsLinearMDPStage (P h) (r h) φ μ θ

-- The kernels of a linear MDP are Markov kernels.
theorem IsLinearMDP.isMarkovKernel [MeasurableSpace A] {P : Fin H → Kernel (S × A) S}
    {r : Fin H → S × A → ℝ} {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDP P r φ) (h : Fin H) :
    IsMarkovKernel (P h) :=
  ⟨hL.1 h⟩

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

-- The integral of the constant `1` against a signed measure is its total mass.
private theorem integral_one_signedMeasure (μ : SignedMeasure S) :
    ∫ᵛ _x, (1 : ℝ) ∂<•μ = μ univ := by
  have := SignedMeasure.isFiniteMeasure_variation μ
  simp [VectorMeasure.integral_const]

-- The inner product of `ℝ^ι` as a sum of coordinate products.
private theorem inner_eq_sum (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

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

/-! ### Properties recorded with the definition -/

/-- **The features of a linear MDP lie in an affine hyperplane.** Let
$\mathbb{P}(\cdot \mid x, a)$, for $(x, a) \in S \times A$, be probability measures on a
measurable space $S$, for instance the values of the transition kernel of one stage of an episodic
Markov decision process.
Let $\phi : S \times A \to \mathbb{R}^d$ and $d$ signed measures
$\mu = (\mu^{(i)})_{i \in \iota}$ on $S$ satisfy
$\mathbb{P}(B \mid x, a) = \phi(x, a)^{\mathsf T} \mu(B)$, that is,
$\mathbb{P}(B \mid x, a) = \sum_i \phi(x, a)_i \, \mu^{(i)}(B)$, for all $(x, a)$ and every
measurable $B \subseteq S$, as at each stage of a linear MDP. Then, for all $(x, a)$,

$$
\phi(x, a)^{\mathsf T} \mu(S) = 1, \qquad
\phi(x, a)^{\mathsf T} \mu(B) \ge 0 \quad \text{for every measurable } B \subseteq S .
$$

If $S$ and $A$ are nonempty, the vector of total masses $\mu(S)$ is not $0$, so the image of
$\phi$ lies in the affine hyperplane $\{\psi \in \mathbb{R}^d : \psi^{\mathsf T} \mu(S) = 1\}$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition A.1 and the remark after it. -/
theorem linear_transition_feature_constraints (P : S × A → Measure S)
    [∀ xa, IsProbabilityMeasure (P xa)] (φ : S × A → EuclideanSpace ℝ ι)
    (μ : ι → SignedMeasure S)
    (hP : ∀ xa B, MeasurableSet B → (P xa).real B = ∑ i, φ xa i * μ i B) :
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

/-- **Tabular MDPs are linear MDPs.** Let $S$ and $A$ be finite, with any σ-algebras, and consider
an episodic Markov decision process with states $S$ and actions $A$: Markov kernels $\mathbb{P}_h$
from $S \times A$ to $S$ and measurable rewards $r_h$ with values in $[0, 1]$. It is a linear MDP
with $d = |S||A|$ and the feature map $\phi(x, a) = e_{(x, a)}$, the standard basis vector of
$\mathbb{R}^{S \times A}$ at the pair $(x, a)$. At every stage $h$, the signed measures
$\mu_h^{(x, a)} = \mathbb{P}_h(\cdot \mid x, a)$ and the vector
$\theta_h = (r_h(x, a))_{(x, a) \in S \times A}$ represent its transitions and rewards within the
normalization.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Example 2.1. -/
theorem isLinearMDP_tabular [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [MeasurableSpace A] (P : Fin H → Kernel (S × A) S) [∀ h, IsMarkovKernel (P h)]
    (r : Fin H → S × A → ℝ) (hrm : ∀ h, Measurable (r h)) (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) :
    Fintype.card (S × A) = Fintype.card S * Fintype.card A ∧
      IsLinearMDP P r (fun xa => EuclideanSpace.single xa 1) ∧
      ∀ h, IsLinearMDPStage (P h) (r h) (fun xa => EuclideanSpace.single xa 1)
        (fun xa => (P h xa).toSignedMeasure) (WithLp.toLp 2 (r h)) := by
  have hstage : ∀ h, IsLinearMDPStage (P h) (r h) (fun xa => EuclideanSpace.single xa 1)
      (fun xa => (P h xa).toSignedMeasure) (WithLp.toLp 2 (r h)) := fun h =>
    { transition_eq := fun xa B hB => by
        simp [PiLp.single_apply, Measure.toSignedMeasure_apply_measurable hB]
      reward_eq := fun xa => by simp [EuclideanSpace.inner_single_left]
      norm_mass_le := norm_toLp_le_sqrt_card _ fun xa => by
        rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ, abs_one]
      norm_le := norm_toLp_le_sqrt_card _ fun xa => abs_le.2
        ⟨by linarith [(hr h xa).1], (hr h xa).2⟩ }
  exact ⟨Fintype.card_prod S A,
    ⟨fun _ _ => inferInstance, hrm, hr, fun xa => by simp, fun h => ⟨_, _, hstage h⟩⟩, hstage⟩

-- Rewards from features in the probability simplex: `θ ∈ [0, 1]^d` gives `⟪ψ, θ⟫ ∈ [0, 1]`.
private theorem inner_mem_Icc_of_simplex {ψ θ : EuclideanSpace ℝ ι}
    (hψ : (∀ i, 0 ≤ ψ i) ∧ ∑ i, ψ i = 1) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1) :
    ⟪ψ, θ⟫_ℝ ∈ Icc (0 : ℝ) 1 := by
  rw [inner_eq_sum]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hψ.1 i) (hθ i).1, ?_⟩
  calc ∑ i, ψ i * θ i ≤ ∑ i, ψ i := Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right (hψ.1 i) (hθ i).2
    _ = 1 := hψ.2

/-- **Features in the probability simplex give linear MDPs.** Let $S$ and $A$ be measurable spaces,
$\iota$ a finite type with $d$ elements and $\phi : S \times A \to \mathbb{R}^\iota$ a measurable
feature map whose values lie in the probability simplex
$\{\psi : \psi_i \ge 0, \ \sum_i \psi_i = 1\}$. For each stage $h = 0, \dots, H - 1$ let
$\nu_h^{(i)}$, $i \in \iota$, be arbitrary probability measures on $S$ and let
$\theta_h \in \mathbb{R}^d$ satisfy $\lVert \theta_h \rVert_2 \le \sqrt d$ and
$0 \le \langle \phi(x, a), \theta_h \rangle \le 1$ for all $(x, a)$. Then the maps
$(x, a) \mapsto \sum_i \phi(x, a)_i \, \nu_h^{(i)}$ are transition kernels $\mathbb{P}_h$, and
with the rewards $r_h(x, a) = \langle \phi(x, a), \theta_h \rangle$ they make an episodic Markov
decision process that is a linear MDP with feature map $\phi$, with the signed measures
$\mu_h^{(i)} = \nu_h^{(i)}$ and the vectors $\theta_h$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Example 2.2, which takes any $\theta_h$ with
$\lVert \theta_h \rVert_\infty \le 1$, a bound that gives
$\lVert \theta_h \rVert_2 \le \sqrt d$; the setting of its Section 2 asks the rewards to lie in
$[0, 1]$. The source does not state that $\phi$ is measurable, which makes the maps kernels. -/
theorem isLinearMDP_of_simplex [MeasurableSpace A] (φ : S × A → EuclideanSpace ℝ ι)
    (hφm : Measurable φ) (hφ : ∀ xa, (∀ i, 0 ≤ φ xa i) ∧ ∑ i, φ xa i = 1)
    (ν : Fin H → ι → Measure S) [∀ h i, IsProbabilityMeasure (ν h i)]
    (θ : Fin H → EuclideanSpace ℝ ι) (hθ : ∀ h, ‖θ h‖ ≤ √(Fintype.card ι))
    (hr : ∀ h xa, ⟪φ xa, θ h⟫_ℝ ∈ Icc (0 : ℝ) 1) :
    ∃ P : Fin H → Kernel (S × A) S,
      (∀ h xa, P h xa = ∑ i, ENNReal.ofReal (φ xa i) • ν h i) ∧
      IsLinearMDP P (fun h xa => ⟪φ xa, θ h⟫_ℝ) φ ∧
      ∀ h, IsLinearMDPStage (P h) (fun xa => ⟪φ xa, θ h⟫_ℝ) φ (fun i => (ν h i).toSignedMeasure)
        (θ h) := by
  have hcoord : ∀ i, Measurable fun xa => φ xa i := fun i =>
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hφm)
  let P : Fin H → Kernel (S × A) S := fun h =>
    { toFun := fun xa => ∑ i, ENNReal.ofReal (φ xa i) • ν h i
      measurable' := Measure.measurable_of_measurable_coe _ fun B _ => by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun i _ =>
          (ENNReal.measurable_ofReal.comp (hcoord i)).mul_const _ }
  have hreal : ∀ h xa B, (∑ i, ENNReal.ofReal (φ xa i) • ν h i).real B =
      ∑ i, φ xa i * (ν h i).real B := fun h xa B => by
    simp only [measureReal_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hφ xa).1 i)]
  have hprob : ∀ h xa, IsProbabilityMeasure (∑ i, ENNReal.ofReal (φ xa i) • ν h i) :=
    fun h xa => ⟨by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, measure_univ,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hφ xa).1 i, (hφ xa).2, ENNReal.ofReal_one]⟩
  have hstage : ∀ h, IsLinearMDPStage (P h) (fun xa => ⟪φ xa, θ h⟫_ℝ) φ
      (fun i => (ν h i).toSignedMeasure) (θ h) := fun h =>
    { transition_eq := fun xa B hB => by
        simp only [P, Kernel.coe_mk, hreal, Measure.toSignedMeasure_apply_measurable hB]
      reward_eq := fun xa => rfl
      norm_mass_le := norm_toLp_le_sqrt_card _ fun i => by
        rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ, abs_one]
      norm_le := hθ h }
  have hnorm : ∀ xa, ‖φ xa‖ ≤ 1 := fun xa => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    calc ∑ i, ‖φ xa i‖ ^ 2 ≤ ∑ i, φ xa i := Finset.sum_le_sum fun i _ => by
          have h0 := (hφ xa).1 i
          have h1 : φ xa i ≤ 1 := (hφ xa).2 ▸ Finset.single_le_sum (fun j _ => (hφ xa).1 j)
            (Finset.mem_univ i)
          rw [Real.norm_of_nonneg h0]
          nlinarith
      _ = 1 := (hφ xa).2
  have hrm : ∀ h, Measurable fun xa => ⟪φ xa, θ h⟫_ℝ := fun h => by
    simp_rw [inner_eq_sum]
    exact Finset.measurable_sum _ fun i _ => (hcoord i).mul_const _
  exact ⟨P, fun _ _ => rfl, ⟨hprob, hrm, hr, hnorm, fun h => ⟨_, _, hstage h⟩⟩, hstage⟩

omit [MeasurableSpace S] in
/-- **Rewards of a linear MDP with features in the probability simplex.** Let $\iota$ be a finite
type and $\phi : S \times A \to \mathbb{R}^\iota$ a feature map whose values lie in the probability
simplex $\{\psi : \psi_i \ge 0, \ \sum_i \psi_i = 1\}$, and consider the rewards
$\langle \phi(x, a), \theta \rangle$ of vectors $\theta \in \mathbb{R}^\iota$.

1. The bound $\lVert \theta \rVert_\infty \le 1$ allows negative rewards: some $\theta$ with
$\lvert \theta_i \rvert \le 1$ for every $i$ gives the reward $-1$ at every pair $(x, a)$ (for
instance $\theta = (-1, \dots, -1)$).
2. If $\theta \in [0, 1]^\iota$, every reward $\langle \phi(x, a), \theta \rangle$ lies in $[0, 1]$.
3. If every standard basis vector $e_i$ is a value of $\phi$, the rewards all lie in $[0, 1]$ if
and only if $\theta \in [0, 1]^\iota$.
4. The same holds when every point of the probability simplex is a value of $\phi$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Example 2.2, which builds linear MDPs from
features in the probability simplex with any $\theta_h$ such that
$\lVert \theta_h \rVert_\infty \le 1$; the source does not state this result. -/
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

/-- **The integrated normalization does not follow from the bound on the total masses.** There are
an episodic Markov decision process with two states, one action and one stage, and a feature map
$\phi$ into $\mathbb{R}^2$ with values in the probability simplex, such that the process is a
linear MDP with feature map $\phi$ and no pair of signed measures $\mu = (\mu^{(1)}, \mu^{(2)})$
that represents its transitions, $\mathbb{P}(B \mid x, a) = \sum_i \phi(x, a)_i \, \mu^{(i)}(B)$
for all $(x, a)$ and every measurable $B$, satisfies the integrated normalization. In particular
the signed measures of the linear MDP, whose vector of total masses has norm at most
$\sqrt 2 = \sqrt d$, do not satisfy it.

Proof idea: the transitions keep the state, the rewards are $0$, and the features of the states
$0$ and $1$ are $(3/5, 2/5)$ and $(2/5, 3/5)$, in the probability simplex. The signed measures
$\mu^{(1)} = 3 \delta_0 - 2 \delta_1$ and $\mu^{(2)} = 3 \delta_1 - 2 \delta_0$ represent the
transitions, with total masses $(1, 1)$. The features span $\mathbb{R}^2$, so every pair that
represents the transitions gives the state $0$ the masses $3$ and $-2$, and the indicator of
$\{0\}$ has integrals of norm $\sqrt{13} > \sqrt 2$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 (the integrated
normalization), and C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement
Learning with Linear Function Approximation*, arXiv:1907.05388v2, Assumption A (the linear MDP and
its normalization); neither source states this result. -/
theorem exists_isLinearMDP_not_integratedNormalization :
    ∃ (P : Fin 1 → Kernel (Bool × Unit) Bool) (r : Fin 1 → Bool × Unit → ℝ)
      (φ : Bool × Unit → EuclideanSpace ℝ (Fin 2)),
      (∀ xa, (∀ i, 0 ≤ φ xa i) ∧ ∑ i, φ xa i = 1) ∧
      IsLinearMDP P r φ ∧ ∀ (h : Fin 1) (μ : Fin 2 → SignedMeasure Bool),
        (∀ xa B, MeasurableSet B → (P h xa).real B = ∑ i, φ xa i * μ i B) →
          ¬ IntegratedNormalization μ := by
  let P : Fin 1 → Kernel (Bool × Unit) Bool := fun _ => Kernel.deterministic Prod.fst measurable_fst
  let φ : Bool × Unit → EuclideanSpace ℝ (Fin 2) := fun xa =>
    if xa.1 then WithLp.toLp 2 ![2 / 5, 3 / 5] else WithLp.toLp 2 ![3 / 5, 2 / 5]
  let δ : Bool → SignedMeasure Bool := fun b => (Measure.dirac b).toSignedMeasure
  let μ : Fin 2 → SignedMeasure Bool := ![(3 : ℝ) • δ false - (2 : ℝ) • δ true,
    (3 : ℝ) • δ true - (2 : ℝ) • δ false]
  have hδ : ∀ b B, MeasurableSet B → δ b B = (Measure.dirac b).real B := fun b B hB =>
    Measure.toSignedMeasure_apply_measurable hB
  have hδu : ∀ b, δ b univ = 1 := fun b => by rw [hδ b univ MeasurableSet.univ, probReal_univ]
  refine ⟨P, fun _ _ => 0, φ, fun xa => ?_, ⟨fun _ _ => inferInstance, fun _ => measurable_const,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, fun xa => ?_, fun h => ⟨μ, 0, ?_⟩⟩, fun h μ' hP hμ' => ?_⟩
  · refine ⟨fun i => ?_, ?_⟩ <;> rcases xa with ⟨_ | _, _⟩
    all_goals first
      | (fin_cases i <;> simp [φ] <;> norm_num)
      | (simp [φ, Fin.sum_univ_two]; norm_num)
  · rcases xa with ⟨_ | _, _⟩ <;>
      simp [φ, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num
  · refine ⟨fun xa B hB => ?_, fun xa => by simp, ?_, by simp⟩
    · rcases xa with ⟨_ | _, _⟩ <;>
        simp [P, φ, μ, Fin.sum_univ_two, sub_apply, smul_apply, hδ _ B hB,
          Kernel.deterministic_apply] <;> ring
    · refine norm_toLp_le_sqrt_card _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
        simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_apply, smul_apply,
          smul_eq_mul, hδu] <;> norm_num
  · -- Every representing family has `μ'^{(1)}({false}) = 3` and `μ'^{(2)}({false}) = -2`.
    have hf := hP (false, ()) {false} (measurableSet_singleton false)
    have ht := hP (true, ()) {false} (measurableSet_singleton false)
    simp only [P, φ, Fin.sum_univ_two, Kernel.deterministic_apply,
      Measure.dirac_real_apply_of_mem (mem_singleton false)] at hf ht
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
infinite measurable space in which singletons are measurable, $A$ a nonempty measurable space,
$H \ge 1$, and
take $d = 1$ with the constant feature map $\phi(x, a) = 1$. Then the transition kernels
$\mathbb{P}_h(\cdot \mid x, a)$ of the linear MDPs with feature map $\phi$, at all stages and
pairs $(x, a)$ and read as signed measures, span an infinite-dimensional real vector space: no
finite number of parameters, entering linearly, describes them, although $\phi$ is fixed and
$d = 1$.

Proof idea: for every $y \in S$, the process whose transition kernels are constant, equal to the
Dirac measure $\delta_y$, with zero rewards, is a linear MDP with feature map $\phi$ (with
$\mu_h = \delta_y$), and the Dirac measures $\delta_y$, $y \in S$, are linearly independent.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Section 2.1, the remark after Assumption A that
the transition model of a linear MDP can still have infinite degrees of freedom since the measures
$\mu_h$ are unknown. -/
theorem not_finiteDimensional_span_transition [MeasurableSpace A] [Infinite S]
    [MeasurableSingletonClass S] [Nonempty A] [NeZero H] :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ {σ : SignedMeasure S |
      ∃ (P : Fin H → Kernel (S × A) S) (r : Fin H → S × A → ℝ),
        IsLinearMDP P r (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
          ∃ h xa, ∀ B, MeasurableSet B → σ B = (P h xa).real B}) := by
  intro hfin
  set T : Set (SignedMeasure S) := {σ | ∃ (P : Fin H → Kernel (S × A) S)
    (r : Fin H → S × A → ℝ),
    IsLinearMDP P r (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ∃ h xa, ∀ B, MeasurableSet B → σ B = (P h xa).real B}
  have hmem : ∀ y : S, (Measure.dirac y).toSignedMeasure ∈ Submodule.span ℝ T := fun y =>
    Submodule.subset_span ⟨fun _ => Kernel.const (S × A) (Measure.dirac y), fun _ _ => 0,
      ⟨fun _ _ => by rw [Kernel.const_apply]; infer_instance, fun _ => measurable_const,
        fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp,
        fun h => ⟨fun _ => (Measure.dirac y).toSignedMeasure, 0,
          ⟨fun xa B hB => by
              simp [Kernel.const_apply, Measure.toSignedMeasure_apply_measurable hB],
            fun xa => by simp,
            norm_toLp_le_sqrt_card _ fun i => by
              simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ], by simp⟩⟩⟩,
      0, (y, Classical.arbitrary A), fun B hB => by
        rw [Kernel.const_apply]; exact Measure.toSignedMeasure_apply_measurable hB⟩
  have hli : LinearIndependent ℝ fun y : S => (⟨_, hmem y⟩ : Submodule.span ℝ T) :=
    LinearIndependent.of_comp (Submodule.span ℝ T).subtype linearIndependent_dirac
  exact @not_finite S _ hli.finite

/-! ### Linear realizability of the optimal action values -/

-- On a state space with measurable singletons, signed measures `μ_i` that represent a kernel given
-- by probability mass functions, `P(B | x, a) = ∑ i, φ(x, a)_i μ_i(B)` for measurable `B`, give
-- the linear kernel of `LinearBellmanClosure`: `P(x' | x, a) = φ(x, a) ⬝ᵥ ν(x')` with
-- `ν(x') = (μ_i({x'}))_i`.
theorem exists_pmf_linear_of_transition_eq [MeasurableSingletonClass S] (P : S → A → PMF S)
    (φ : S → A → ι → ℝ) (μ : ι → SignedMeasure S)
    (hP : ∀ x a B, MeasurableSet B → (P x a).toMeasure.real B = ∑ i, φ x a i * μ i B) :
    ∃ ν : S → ι → ℝ, ∀ x x' a, (P x a x').toReal = φ x a ⬝ᵥ ν x' :=
  ⟨fun x' i => μ i {x'}, fun x x' a => by
    rw [← PMF.toMeasure_apply_singleton (P x a) x' (measurableSet_singleton x'), ← measureReal_def,
      hP x a {x'} (measurableSet_singleton x')]
    rfl⟩

/-- **Linear realizability of the optimal action values does not give a linear MDP.** There are a
reward $r$ with values in $[0, 1]$, a transition kernel $P$ assigning to each pair $(x, a)$ a
probability mass function $P(\cdot \mid x, a)$, and a feature map $\phi$ into $\mathbb{R}^1$, on
one state $x$ and two actions, with the following properties. Let $V_k$ be the finite-horizon
optimal value with $k$ steps remaining ($k$ steps of undiscounted value iteration from the zero
terminal value) and $Q_k(x, a) = r(x, a) + \sum_{x'} P(x' \mid x, a) V_k(x')$, so that $Q_k$ gives
the optimal action values with $k + 1$ steps remaining, by the Bellman optimality equation, of
the stationary episodic Markov decision process with reward $r$ and kernel $P$: at the stage
$h \in \{0, \dots, H - 1\}$ of an episode of $H$ stages they are $Q_{H - 1 - h}$.

1. Every $Q_k$ is linear in the features: $Q_k(x, a) = \phi(x, a)^{\mathsf T} w_k$ for some
$w_k \in \mathbb{R}^1$.
2. No signed measure $\mu$ represents the kernel, read as probability measures:
$P(B \mid x, a) = \phi(x, a) \, \mu(B)$ fails for some pair $(x, a)$ and some measurable set $B$.
3. Hence, for every horizon $H \ge 1$, the episodic Markov decision process with the kernel $P$,
read as the transition kernel $(x, a) \mapsto P(\cdot \mid x, a)$ (measurable, as every map on a
finite space with every subset measurable is), and the reward $r$ at every stage is not a linear
MDP with feature map $\phi$.

Proof idea: the witness of part 2 of the Bellman-closure theorem for linear action values, with
zero reward, the only kernel on one state and the features $1$ and $0$ of the two actions, has
every optimal action value equal to $0$, while signed measures that represent its kernel would
give the vectors $(\mu(\{x'\}))$ of a kernel linear in the features, which would give mass $0$ to
the state after the action of feature $0$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Assumption A (the linear MDP) and Eq. (2)
(the Bellman optimality equation); the source does not state this result. -/
theorem exists_optimal_qValue_linear_not_isLinearMDP :
    ∃ (r : Unit → Bool → ℝ) (P : Unit → Bool → PMF Unit) (φ : Unit → Bool → Fin 1 → ℝ),
      (∀ x a, r x a ∈ Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
          (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ) ∧
      (¬ ∃ μ : Fin 1 → SignedMeasure Unit, ∀ x a B, MeasurableSet B →
          (P x a).toMeasure.real B = ∑ i, φ x a i * μ i B) ∧
      ∀ H, 0 < H → ¬ IsLinearMDP (H := H)
        (fun _ => Kernel.ofFunOfCountable fun xa : Unit × Bool => (P xa.1 xa.2).toMeasure)
        (fun _ xa => r xa.1 xa.2)
        (fun xa => (WithLp.toLp 2 (φ xa.1 xa.2) : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨r, P, φ, hr, -, hreal, hnot, -⟩ := exists_realizable_not_linear_transition
  have hrep : ¬ ∃ μ : Fin 1 → SignedMeasure Unit, ∀ x a B, MeasurableSet B →
      (P x a).toMeasure.real B = ∑ i, φ x a i * μ i B := fun ⟨μ, hμ⟩ =>
    hnot (exists_pmf_linear_of_transition_eq P φ μ hμ)
  refine ⟨r, P, φ, hr, hreal, hrep, fun H hH hL => ?_⟩
  obtain ⟨μ, θ, hst⟩ := hL.2.2.2.2 ⟨0, hH⟩
  exact hrep ⟨μ, fun x a B hB => hst.transition_eq (x, a) B hB⟩

end Cslib.Algorithms.Lean.MarkovDecision
