/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpisodicKernelMDP
public import CSLibExt.Algorithms.Lean.MDP.LinearMDP
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Action values in a linear MDP

In an episodic linear MDP (`CSLibExt.Algorithms.Lean.MDP.LinearMDP`), the action values of a
deterministic Markov policy with measurable maps, as
`CSLibExt.Algorithms.Lean.MDP.EpisodicKernelMDP` defines them, are linear in the feature map, with
weights bounded under the integrated normalization.

## Main results

* `EpisodicKernelMDP.actionValue_eq_inner_of_isLinearMDP`: in a linear MDP with signed measures
  `μ_h` and vectors `θ_h`, `Q^π_h(x, a) = ⟪φ(x, a), w^π_h⟫` with
  `w^π_h = θ_h + ∫ V^π_{h+1} dμ_h`, and `‖w^π_h‖ ≤ 2 H √d` when `μ_h` satisfies the integrated
  normalization.

## Implementation notes

* The weights are written with Mathlib's integral of a real function against a vector measure:
  the coordinates of `∫ V dμ_h` are `∫ᵛ x, V x ∂<•μ_h^{(i)}`, as in `IntegratedNormalization`.

## References

* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, Mathematics of Operations Research 48(3) (2023), 1496–1521 (not read);
  arXiv:1907.05388v2 (the version read): Proposition 2.3 and Lemma B.1.
* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing Systems 33
  (2020), 20095–20107 (the version read): Definition 1 and its footnote 2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace EpisodicKernelMDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}

-- The value of a finite signed linear combination of signed measures at a set.
private theorem finset_sum_smul_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (μ : ι → SignedMeasure S) (B : Set S) :
    (∑ i ∈ s, c i • μ i) B = ∑ i ∈ s, c i * μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp

omit [MeasurableSpace A] in
-- At a stage of a linear MDP, the integral of a bounded measurable function against the transition
-- from `(x, a)` is `∑ i, φ(x, a)_i ∫ f dμ^{(i)}`.
private theorem integral_eq_sum_of_isLinearMDPStage {ι : Type*} [Fintype ι]
    {Ph : S × A → Measure S} {rh : S × A → ℝ} {φ : S × A → EuclideanSpace ℝ ι}
    {μ : ι → SignedMeasure S} {θ : EuclideanSpace ℝ ι} (hst : IsLinearMDPStage Ph rh φ μ θ)
    (xa : S × A) [IsFiniteMeasure (Ph xa)] {f : S → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂Ph xa = ∑ i, φ xa i * ∫ᵛ x, f x ∂<•μ i := by
  have hsum : (Ph xa).toSignedMeasure = ∑ i, φ xa i • μ i := by
    refine VectorMeasure.ext fun B hB => ?_
    rw [Measure.toSignedMeasure_apply_measurable hB, hst.transition_eq xa B hB,
      finset_sum_smul_apply]
  have hint : ∀ i ∈ (Finset.univ : Finset ι), (φ xa i • μ i).Integrable f := fun i _ => by
    have := SignedMeasure.isFiniteMeasure_variation (μ i)
    exact VectorMeasure.Integrable.smul_vectorMeasure (μ := μ i)
      (Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)) _
  rw [← VectorMeasure.integral_toSignedMeasure, hsum,
    VectorMeasure.integral_finsetSum_vectorMeasure hint]
  simp [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]

/-- **Action values are linear in a linear MDP.** Let $(\mathbb{P}, r)$ be a linear MDP with feature
map $\phi : S \times A \to \mathbb{R}^d$, signed measures $\mu_h = (\mu_h^{(i)})_{i}$ and vectors
$\theta_h$ at its stages $h = 0, \dots, H - 1$, with rewards in $[0, 1]$ and
$\lVert \theta_h \rVert_2 \le \sqrt d$. Let $\pi = (\pi_h)_h$ be a deterministic Markov policy
whose maps $\pi_h : S \to A$ are measurable, with values $V^\pi_h$ and action values
$Q^\pi_h = r_h + \mathbb{P}_h V^\pi_{h+1}$, and for each stage $h$ let

$$
w^\pi_h = \theta_h + \int_S V^\pi_{h+1}(x') \, d\mu_h(x') \in \mathbb{R}^d,
$$

the vector with coordinates $\theta_{h,i} + \int_S V^\pi_{h+1} \, d\mu_h^{(i)}$.
1. $Q^\pi_h(x, a) = \langle \phi(x, a), w^\pi_h \rangle$ for all $(x, a)$.
2. If $\mu_h$ satisfies the integrated normalization,
   $\lVert \int g \, d\mu_h \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$, then
   $\lVert w^\pi_h \rVert_2 \le 2 H \sqrt d$.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, Mathematics of Operations Research 48(3) (2023), 1496–1521 (not
read); numbering of arXiv:1907.05388v2 (the version read): Proposition 2.3, with its proof in
Appendix A, for item 1, and Lemma B.1, for item 2, which is stated there under the normalization
$\lVert \mu_h(\mathcal{S}) \rVert_2 \le \sqrt d$ of the total masses; the source states both for a
policy with no measurability condition.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing Systems 33
(2020), 20095–20107 (the version read): Definition 1 and its footnote 2, which record the integrated
normalization and refer to the proof of Lemma B.1 of Jin et al., for item 2.
-/
theorem actionValue_eq_inner_of_isLinearMDP {ι : Type*} [Fintype ι]
    {P : Fin H → Kernel (S × A) S} {r : Fin H → S × A → ℝ} {φ : S × A → EuclideanSpace ℝ ι}
    (hL : IsLinearMDP P r φ) {μ : Fin H → ι → SignedMeasure S} {θ : Fin H → EuclideanSpace ℝ ι}
    (hst : ∀ h, IsLinearMDPStage (P h) (r h) φ (μ h) (θ h)) (π : Fin H → S → A)
    (hπ : ∀ h, Measurable (π h)) (h : Fin H) :
    (∀ xa, actionValue P r π hπ h xa =
      ⟪φ xa, θ h + WithLp.toLp 2 fun i =>
        ∫ᵛ x', policyValue P r π hπ h.succ x' ∂<•μ h i⟫_ℝ) ∧
    (IntegratedNormalization (μ h) →
      ‖θ h + WithLp.toLp 2 fun i => ∫ᵛ x', policyValue P r π hπ h.succ x' ∂<•μ h i‖ ≤
        2 * H * √(Fintype.card ι)) := by
  have := hL.isMarkovKernel
  have hV := measurable_policyValue (P := P) hL.2.1 hπ h.succ
  have hVb := policyValue_mem_Icc (P := P) hL.2.2.1 hπ h.succ
  refine ⟨fun xa => ?_, fun hμ => ?_⟩
  · have := hL.1 h xa
    rw [actionValue, integral_eq_sum_of_isLinearMDPStage (hst h) xa hV (C := H) fun x => by
        rw [Real.norm_of_nonneg (hVb x).1]; exact (hVb x).2,
      (hst h).reward_eq xa, inner_add_right]
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  · have hH : (1 : ℝ) ≤ H := by exact_mod_cast Nat.one_le_of_lt h.isLt
    have hsq : 0 ≤ √(Fintype.card ι : ℝ) := Real.sqrt_nonneg _
    calc _ ≤ ‖θ h‖ + ‖(WithLp.toLp 2 fun i =>
            ∫ᵛ x', policyValue P r π hπ h.succ x' ∂<•μ h i : EuclideanSpace ℝ ι)‖ :=
          norm_add_le _ _
      _ ≤ √(Fintype.card ι) + H * √(Fintype.card ι) :=
          add_le_add (hst h).norm_le (hμ.norm_integral_le (by positivity) hV hVb)
      _ ≤ 2 * H * √(Fintype.card ι) := by nlinarith

end EpisodicKernelMDP

end Cslib.Algorithms.Lean.MarkovDecision
