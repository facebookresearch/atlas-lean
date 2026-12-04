/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMDP
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Low-rank Markov decision processes

An episodic Markov decision process with horizon `H`, a measurable state space `S` and a
measurable action space `A` has transition kernels `T : Fin H → ProbabilityTheory.Kernel (S × A) S`
that may depend on the stage, a fixed starting state `x₀` and a single available action `a₀` at
time `0`. A transition operator `T` admits a low-rank decomposition of dimension `d` if
`T(B | x, a) = ⟪φ(x, a), μ(B)⟫ = ∑ i, φ(x, a)_i μ^{(i)}(B)` for every measurable `B`, for an
embedding `φ` into `ℝ^d` with `‖φ(x, a)‖ ≤ 1` and `d` signed measures `μ^{(i)}` with the integrated
normalization `IntegratedNormalization` of `CSLibExt.Algorithms.Lean.MDP.LinearMDP`; the process is
a low-rank MDP of dimension `d` if every `T h` admits one. Vectors of `ℝ^d` are those of
`EuclideanSpace ℝ ι`, for a finite type `ι` with `d` elements, or of
`EuclideanSpace ℝ (Fin d)` where the dimension is a natural number `d`.

## Main definitions

* `IsLowRankDecomposition T φ μ`: the embeddings `φ` and `μ` form a low-rank decomposition of `T`.
* `AdmitsLowRankDecomposition T d`: every `T(· | x, a)` is a probability measure and `T` has a
  low-rank decomposition of dimension `d`.
* `IsLowRankMDP T d`: every stage of the process admits a low-rank decomposition of dimension `d`.
* `IsLowRankRealizable T Φ Υ`: finite classes `Φ` and `Υ` contain the two embeddings of a low-rank
  decomposition of every stage (Assumption 1 of the source).
* `stateActionLaw T x₀ a₀ π h`: the state-action distribution `d^π_h` of a policy `π`, which for
  Markov kernels and `h ≤ H` is the law of `(x_h, a_h)` when `π` is executed.
* `IsUniformlyAccurateModel T x₀ a₀ φ μ ε`: the model with embeddings `φ h` and `μ h` is uniformly
  `ε`-accurate, `E[‖⟪φ_h(x_h, a_h), μ_h(·)⟫ - T_h(· | x_h, a_h)‖_TV | π] ≤ ε` for every policy and
  stage (Eq. (1) of the source).

## Main results

* `AdmitsLowRankDecomposition.finrank_span_le_and_mono`: the dimension need not be the rank. The
  transition laws of an operator with a decomposition of dimension `d` span a space of dimension at
  most `d`, and the operator has decompositions of every larger dimension.
* `IsLowRankDecomposition.not_unique`: the factorization is not unique. Applying an orthogonal map
  to both embeddings gives another decomposition, and when some `T(· | x, a)` is a probability
  measure, the orthogonal map `-1` changes both embeddings.
* `IsUniformlyAccurateModel.lintegral_backup_error_le`: Lemma 1 of the source. For Markov
  transition kernels, an accurate model makes the Bellman backup of every measurable
  `V : S → [0, 1]` approximately linear in the model's first embedding, with the parameter
  `∫ V dμ_h` for all policies.
* `IsLinearMDP.isLowRankMDP`: a linear MDP whose signed measures satisfy the integrated
  normalization is a low-rank MDP whose first embedding at every stage is its feature map.

The source's Proposition 5, that the low-rank assumption alone allows no guarantee independent of
the number of states, is `exists_lowRankMDP_suboptimal` of
`CSLibExt.Algorithms.Lean.MDP.LowRankMDPLowerBound`.

## Implementation notes

* The source writes the transition operators and the second embedding as densities with respect to
  a reference measure `dx'`: `T(x' | x, a) = ⟪φ(x, a), μ(x')⟫` and `∫ μ(x) g(x) dx`. Here the second
  embedding is a vector `μ : ι → SignedMeasure S` of signed measures, which for a density is
  `μ^{(i)}(B) = ∫_B μ(x')_i dx'`, as in `IsLinearMDP`, and the factorization is asked on the
  measurable sets. Its integrals are Mathlib's integrals against vector measures,
  `∫ᵛ x, g x ∂<•μ i`.
* The source does not say how it normalizes the total variation norm in Eq. (1).
  `IsUniformlyAccurateModel` uses `sup_B |σ(B) - P(B)|` over the measurable sets `B`, which needs no
  condition on the model's transition `σ` in Lemma 1. Mathlib's `VectorMeasure.etvDist`, the total
  variation of `σ - P`, bounds it, and is twice it when `P` is a probability measure and `σ` has
  total mass one (`iSup_eNorm_sum_sub_le_etvDist`), so the condition with `etvDist` implies it
  (`IsUniformlyAccurateModel.of_lintegral_etvDist_le`).
* Expectations over `(x_h, a_h)` are lower Lebesgue integrals `∫⁻` of functions with values in
  `[0, ∞]`, against `stateActionLaw`. They need no measurability of the model's embeddings, which
  the source does not assume, and they are the expectations when the integrands are measurable.
* A policy is a kernel `π : Kernel S A`, a measurable map from states to laws of actions, so that
  the state-action distributions are defined; `IsUniformlyAccurateModel` and Lemma 1 quantify over
  the Markov kernels. The definitions take any measurable action space; the source's is finite.

## References

* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, NeurIPS 2020, arXiv:2006.10814v2, Section 2,
  Definition 1, Assumption 1, Eq. (1), Lemma 1 and its proof in Appendix A.1, and Section 3.
* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, arXiv:1907.05388v2, Assumption A.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A ι : Type*} [MeasurableSpace S] [Fintype ι]

/-! ### Low-rank decompositions and low-rank MDPs -/

/-- **Low-rank decomposition of a transition operator with given embeddings.** Let $S$ be a
measurable space of states, $A$ a type of actions and $\iota$ a finite type with $d$ elements, and
let $T$ assign to each pair $(x, a) \in S \times A$ a measure $T(\cdot \mid x, a)$ on $S$. Two
embeddings, $\phi : S \times A \to \mathbb{R}^d$, into the Euclidean space $\mathbb{R}^\iota$, and
$\mu = (\mu^{(i)})_{i \in \iota}$, a vector of $d$ signed measures on $S$, form a *low-rank
decomposition* of $T$ if

$$
T(B \mid x, a) = \langle \phi(x, a), \mu(B) \rangle
  = \sum_{i \in \iota} \phi(x, a)_i \, \mu^{(i)}(B)
$$

for all $(x, a)$ and every measurable $B \subseteq S$, where $T(B \mid x, a)$ is the real value of
the measure ($0$ if it is infinite), under the normalization $\lVert \phi(x, a) \rVert_2 \le 1$ for
all $(x, a)$ and the integrated normalization $\lVert \int_S g \, d\mu \rVert_2 \le \sqrt d$ for
every measurable $g : S \to [0, 1]$ (`IntegratedNormalization`).

The source writes the factorization for densities, $T(x' \mid x, a) =
\langle \phi^\star(x, a), \mu^\star(x') \rangle$, and the normalization with
$\int \mu^\star(x) g(x) \, dx$; here the second embedding is the vector of signed measures
$\mu^{(i)}(B) = \int_B \mu^\star(x')_i \, dx'$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1. -/
structure IsLowRankDecomposition (T : S × A → Measure S) (φ : S × A → EuclideanSpace ℝ ι)
    (μ : ι → SignedMeasure S) : Prop where
  transition_eq : ∀ xa B, MeasurableSet B → (T xa).real B = ∑ i, φ xa i * μ i B
  norm_le_one : ∀ xa, ‖φ xa‖ ≤ 1
  integratedNormalization : IntegratedNormalization μ

/-- **Transition operator admitting a low-rank decomposition.** Let $S$ be a measurable space of
states, $A$ a type of actions and $d \in \mathbb{N}$, and let $T$ assign to each pair
$(x, a) \in S \times A$ a measure $T(\cdot \mid x, a)$ on $S$. Then $T$ is a transition operator
$S \times A \to \Delta(S)$ that *admits a low-rank decomposition with dimension* $d$ if every
$T(\cdot \mid x, a)$ is a probability measure and there are embeddings
$\phi : S \times A \to \mathbb{R}^d$ and $\mu = (\mu^{(1)}, \dots, \mu^{(d)})$, $d$ signed measures
on $S$, that form a low-rank decomposition of $T$ (`IsLowRankDecomposition`):
$T(B \mid x, a) = \sum_{i=1}^d \phi(x, a)_i \, \mu^{(i)}(B)$ for all $(x, a)$ and every measurable
$B \subseteq S$, $\lVert \phi(x, a) \rVert_2 \le 1$ for all $(x, a)$, and
$\lVert \int_S g \, d\mu \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$. Here
$\mathbb{R}^d$ is the Euclidean space indexed by $\{0, \dots, d - 1\}$, and the embeddings are only
asserted to exist.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1. -/
def AdmitsLowRankDecomposition (T : S × A → Measure S) (d : ℕ) : Prop :=
  (∀ xa, IsProbabilityMeasure (T xa)) ∧
    ∃ (φ : S × A → EuclideanSpace ℝ (Fin d)) (μ : Fin d → SignedMeasure S),
      IsLowRankDecomposition T φ μ

/-- **Low-rank Markov decision process.** Consider an episodic Markov decision process with a
measurable state space $S$, a measurable action space $A$ and stages $h = 0, \dots, H - 1$, given
by transition kernels $T_h$ from $S \times A$ to $S$, measurable maps
$(x, a) \mapsto T_h(\cdot \mid x, a)$ into the measures on $S$ for the product σ-algebra on
$S \times A$, which may depend on the stage. The process is a *low-rank MDP of dimension* $d$ if
every $T_h$ admits a low-rank decomposition with dimension $d$ (`AdmitsLowRankDecomposition`,
`isLowRankMDP_iff`): every $T_h(\cdot \mid x, a)$ is a probability measure, and there are
embeddings $\phi^\star_h : S \times A \to \mathbb{R}^d$ and $\mu^\star_h$, $d$ signed measures on
$S$, that form a low-rank decomposition of $T_h$ (`IsLowRankDecomposition`):
$T_h(B \mid x, a) = \sum_{i=1}^d \phi^\star_h(x, a)_i \, \mu^{\star (i)}_h(B)$ for all $(x, a)$ and
every measurable $B \subseteq S$, $\lVert \phi^\star_h(x, a) \rVert_2 \le 1$ for all $(x, a)$, and
$\lVert \int_S g \, d\mu^\star_h \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$. The
embeddings are only asserted to exist, stage by stage. The starting state and the action at time
$0$ play no part in the definition; the source takes $A$ finite, which the definition does not use.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2 (the episodic setting with
the non-stationary transition operators $T_h$) and Definition 1. -/
def IsLowRankMDP [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S) (d : ℕ) : Prop :=
  ∀ h, (∀ xa, IsProbabilityMeasure (T h xa)) ∧
    ∃ (φ : S × A → EuclideanSpace ℝ (Fin d)) (μ : Fin d → SignedMeasure S),
      IsLowRankDecomposition (T h) φ μ

-- A process is a low-rank MDP of dimension `d` exactly when each of its transition kernels admits a
-- low-rank decomposition of dimension `d`.
theorem isLowRankMDP_iff [MeasurableSpace A] {H d : ℕ} {T : Fin H → Kernel (S × A) S} :
    IsLowRankMDP T d ↔ ∀ h, AdmitsLowRankDecomposition (T h) d :=
  Iff.rfl

/-- **Realizability of a low-rank MDP by finite classes of embeddings.** Consider an episodic Markov
decision process with a measurable state space $S$, a measurable action space $A$ and transition
kernels $T_h$ from $S \times A$ to $S$ for the stages $h = 0, \dots, H - 1$, and let $\Phi$ be a set
of maps $S \times A \to \mathbb{R}^d$ and $\Upsilon$ a set of vectors of $d$ signed measures on $S$.
The process is *realizable* by the classes $\Phi$ and $\Upsilon$ if every $T_h(\cdot \mid x, a)$ is
a probability measure, $\Phi$ and $\Upsilon$ are finite, and for every stage $h$ some
$\phi^\star_h \in \Phi$ and $\mu^\star_h \in \Upsilon$ form a low-rank decomposition of $T_h$
(`IsLowRankDecomposition`). As in `IsLowRankDecomposition`, the candidate second embeddings are
read as vectors of signed measures.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2, Assumption 1
($\phi^\star_h \in \Phi$ and $\mu^\star_h \in \Upsilon$ for every $h$) and the finiteness of the
classes stated after it. -/
def IsLowRankRealizable [MeasurableSpace A] {H d : ℕ} (T : Fin H → Kernel (S × A) S)
    (Φ : Set (S × A → EuclideanSpace ℝ (Fin d))) (Υ : Set (Fin d → SignedMeasure S)) : Prop :=
  (∀ h xa, IsProbabilityMeasure (T h xa)) ∧ Φ.Finite ∧ Υ.Finite ∧
    ∀ h, ∃ φ ∈ Φ, ∃ μ ∈ Υ, IsLowRankDecomposition (T h) φ μ

-- The kernels of a low-rank MDP are Markov kernels.
theorem IsLowRankMDP.isMarkovKernel [MeasurableSpace A] {H d : ℕ}
    {T : Fin H → Kernel (S × A) S} (hT : IsLowRankMDP T d) (h : Fin H) : IsMarkovKernel (T h) :=
  ⟨(hT h).1⟩

-- A process realizable by finite classes is a low-rank MDP.
theorem IsLowRankRealizable.isLowRankMDP [MeasurableSpace A] {H d : ℕ}
    {T : Fin H → Kernel (S × A) S} {Φ : Set (S × A → EuclideanSpace ℝ (Fin d))}
    {Υ : Set (Fin d → SignedMeasure S)}
    (hT : IsLowRankRealizable T Φ Υ) : IsLowRankMDP T d := fun h => by
  obtain ⟨φ, -, μ, -, hd⟩ := hT.2.2.2 h
  exact ⟨hT.1 h, φ, μ, hd⟩

/-! ### Elementary facts -/

-- The inner product of `ℝ^ι` as a sum of coordinate products.
private theorem inner_eq_sum_mul (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

-- A measurable function with values in `[0, 1]` is integrable against every signed measure.
private theorem integrable_of_mem_Icc (ν : SignedMeasure S) {g : S → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : ν.Integrable g := by
  have := SignedMeasure.isFiniteMeasure_variation ν
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
  exact (hg01 x).2

-- The integral of `g` against `∑ i, c i • μ i` is `∑ i, c i * ∫ g dμ i`.
private theorem integral_sum_smul (μ : ι → SignedMeasure S) (c : ι → ℝ) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•(∑ i, c i • μ i) = ∑ i, c i * ∫ᵛ x, g x ∂<•μ i := by
  rw [VectorMeasure.integral_finsetSum_vectorMeasure fun i _ =>
    integrable_of_mem_Icc (c i • μ i) hg hg01]
  simp [VectorMeasure.integral_smul_vectorMeasure]

/-! ### The dimension -/

namespace IsLowRankDecomposition

variable {T : S × A → Measure S}

-- Appending a zero coordinate to the first embedding and the zero measure to the second keeps a
-- low-rank decomposition, in dimension `d + 1`.
theorem snoc {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)} {μ : Fin d → SignedMeasure S}
    (hT : IsLowRankDecomposition T φ μ) :
    IsLowRankDecomposition T (fun xa => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (φ xa).ofLp 0))
      (Fin.snoc (α := fun _ => SignedMeasure S) μ 0) where
  transition_eq xa B hB := by
    rw [hT.transition_eq xa B hB, Fin.sum_univ_castSucc]
    simp
  norm_le_one xa := by
    have := hT.norm_le_one xa
    rw [EuclideanSpace.norm_eq] at this ⊢
    simpa [Fin.sum_univ_castSucc] using this
  integratedNormalization g hg hg01 := by
    have := hT.integratedNormalization g hg hg01
    rw [EuclideanSpace.norm_eq] at this ⊢
    refine le_trans ?_ (this.trans (Real.sqrt_le_sqrt (by simp)))
    simp [Fin.sum_univ_castSucc]

-- Reindexing both embeddings along an equivalence `ι ≃ κ` keeps a low-rank decomposition.
theorem reindex {κ : Type*} [Fintype κ] {φ : S × A → EuclideanSpace ℝ ι}
    {μ : ι → SignedMeasure S} (hT : IsLowRankDecomposition T φ μ) (e : ι ≃ κ) :
    IsLowRankDecomposition T (fun xa => LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (φ xa))
      (fun k => μ (e.symm k)) where
  transition_eq xa B hB := by
    rw [hT.transition_eq xa B hB, ← e.symm.sum_comp]
    simp [Equiv.piCongrLeft'_apply]
  norm_le_one xa := by
    rw [LinearIsometryEquiv.norm_map]
    exact hT.norm_le_one xa
  integratedNormalization g hg hg01 := by
    have h := hT.integratedNormalization g hg hg01
    rw [← Fintype.card_congr e]
    have hv : (WithLp.toLp 2 fun k => ∫ᵛ x, g x ∂<•μ (e.symm k) : EuclideanSpace ℝ κ) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
          (WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•μ i : EuclideanSpace ℝ ι) := by
      ext k
      simp [Equiv.piCongrLeft'_apply]
    rw [hv, LinearIsometryEquiv.norm_map]
    exact h

end IsLowRankDecomposition

-- `T` admits a low-rank decomposition of dimension `|ι|` exactly when it has one whose embeddings
-- are indexed by `ι`.
theorem admitsLowRankDecomposition_card_iff {T : S × A → Measure S} :
    AdmitsLowRankDecomposition T (Fintype.card ι) ↔ (∀ xa, IsProbabilityMeasure (T xa)) ∧
      ∃ (φ : S × A → EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S),
        IsLowRankDecomposition T φ μ := by
  constructor
  · rintro ⟨hP, φ, μ, hd⟩
    exact ⟨hP, _, _, hd.reindex (Fintype.equivFin ι).symm⟩
  · rintro ⟨hP, φ, μ, hd⟩
    exact ⟨hP, _, _, hd.reindex (Fintype.equivFin ι)⟩

/-- **The dimension of a low-rank decomposition bounds the rank and can be increased.** Let $S$ be
a measurable space of states and $A$ a type of actions, and let a transition operator $T$, which
assigns to each pair $(x, a) \in S \times A$ a probability measure $T(\cdot \mid x, a)$ on $S$,
admit a low-rank decomposition with dimension $d$ (`AdmitsLowRankDecomposition`). Then:

1. the signed measures on $S$ that agree with some $T(\cdot \mid x, a)$ on every measurable set span
   a finite-dimensional real vector space of dimension at most $d$, so the rank of $T$, the
   dimension of the space that its transition laws span, is at most $d$;
2. $T$ admits a low-rank decomposition with every dimension $d' \ge d$.

So the dimension of a decomposition need not be the least one, nor the rank of $T$: by item 2 the
dimension $d + 1$ is admitted, and by item 1 it exceeds the rank.

Proof idea: every transition law is the combination $\sum_i \phi(x, a)_i \, \mu^{(i)}$ of the $d$
signed measures of the decomposition. Appending a zero coordinate to $\phi(x, a)$ and the zero
measure to $\mu$ keeps the factorization, the norm of $\phi(x, a)$ and the norms of the integrals,
and $\sqrt d \le \sqrt{d + 1}$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, a decomposition with
dimension $d \in \mathbb{N}$; the source does not state this result. -/
theorem AdmitsLowRankDecomposition.finrank_span_le_and_mono {T : S × A → Measure S} {d : ℕ}
    (hT : AdmitsLowRankDecomposition T d) :
    (FiniteDimensional ℝ (Submodule.span ℝ
        {σ : SignedMeasure S | ∃ xa, ∀ B, MeasurableSet B → σ B = (T xa).real B}) ∧
      Module.finrank ℝ (Submodule.span ℝ
        {σ : SignedMeasure S | ∃ xa, ∀ B, MeasurableSet B → σ B = (T xa).real B}) ≤ d) ∧
    ∀ d', d ≤ d' → AdmitsLowRankDecomposition T d' := by
  refine ⟨?_, fun d' hdd' => ?_⟩
  · obtain ⟨-, φ, μ, hd⟩ := hT
    have hsub : {σ : SignedMeasure S | ∃ xa, ∀ B, MeasurableSet B → σ B = (T xa).real B} ⊆
        Submodule.span ℝ (range μ) := by
      rintro σ ⟨xa, hσ⟩
      have : σ = ∑ i, φ xa i • μ i := VectorMeasure.ext fun B hB => by
        rw [hσ B hB, hd.transition_eq xa B hB]
        simp
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hle := Submodule.span_le.2 hsub
    have : Module.Finite ℝ (Submodule.span ℝ (range μ)) :=
      Module.Finite.span_of_finite ℝ (finite_range μ)
    refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
    calc Module.finrank ℝ (Submodule.span ℝ
          {σ : SignedMeasure S | ∃ xa, ∀ B, MeasurableSet B → σ B = (T xa).real B})
        ≤ Module.finrank ℝ (Submodule.span ℝ (range μ)) := Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin d) := finrank_range_le_card μ
      _ = d := Fintype.card_fin d
  · induction hdd' with
    | refl => exact hT
    | step _ ih =>
      obtain ⟨hP, φ, μ, hd⟩ := ih
      exact ⟨hP, _, _, hd.snoc⟩

/-! ### Rotations of the embeddings -/

-- The coordinates of `U v` for a linear map `U` of `ℝ^ι`: `(U v)_i = ∑ j, (U e_j)_i v_j`.
private theorem apply_eq_sum_single [DecidableEq ι]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) (i : ι) :
    U v i = ∑ j, U (EuclideanSpace.single j 1) i * v j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp [map_sum, map_smul, mul_comm]

-- The signed measures `Uμ` for a linear isometry `U` of `ℝ^ι`: `(Uμ)^{(i)}` is
-- `∑ j, (U e_j)_i μ^{(j)}`, so that `(Uμ)(B) = U(μ(B))` (`rotateMeasures_apply`).
noncomputable def rotateMeasures [DecidableEq ι] (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (μ : ι → SignedMeasure S) : ι → SignedMeasure S :=
  fun i => ∑ j, U (EuclideanSpace.single j 1) i • μ j

-- The vector of values of `Uμ` at `B` is `U` applied to that of `μ`.
theorem rotateMeasures_apply [DecidableEq ι] (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (μ : ι → SignedMeasure S) (i : ι) (B : Set S) :
    rotateMeasures U μ i B = U (WithLp.toLp 2 fun j => μ j B) i := by
  rw [apply_eq_sum_single]
  simp [rotateMeasures]

-- The orthogonal map `-1` negates the signed measures.
theorem rotateMeasures_neg [DecidableEq ι] (μ : ι → SignedMeasure S) :
    rotateMeasures (LinearIsometryEquiv.neg ℝ) μ = -μ := by
  funext i
  ext B hB
  rw [rotateMeasures_apply]
  simp

namespace IsLowRankDecomposition

variable {T : S × A → Measure S} {φ : S × A → EuclideanSpace ℝ ι} {μ : ι → SignedMeasure S}

-- Applying a linear isometry of `ℝ^ι` to both embeddings keeps a low-rank decomposition.
theorem rotate [DecidableEq ι] (hT : IsLowRankDecomposition T φ μ)
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    IsLowRankDecomposition T (fun xa => U (φ xa)) (rotateMeasures U μ) where
  transition_eq xa B hB := by
    rw [hT.transition_eq xa B hB]
    simp_rw [rotateMeasures_apply]
    rw [← inner_eq_sum_mul (U (φ xa)) (U (WithLp.toLp 2 fun j => μ j B)),
      LinearIsometryEquiv.inner_map_map, inner_eq_sum_mul]
  norm_le_one xa := by
    rw [LinearIsometryEquiv.norm_map]
    exact hT.norm_le_one xa
  integratedNormalization g hg hg01 := by
    have hv : (WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•rotateMeasures U μ i : EuclideanSpace ℝ ι) =
        U (WithLp.toLp 2 fun j => ∫ᵛ x, g x ∂<•μ j) := by
      ext i
      rw [apply_eq_sum_single]
      simp only [rotateMeasures, integral_sum_smul μ _ hg hg01]
    rw [hv, LinearIsometryEquiv.norm_map]
    exact hT.integratedNormalization g hg hg01

-- Negating both embeddings keeps a low-rank decomposition.
theorem neg (hT : IsLowRankDecomposition T φ μ) : IsLowRankDecomposition T (-φ) (-μ) where
  transition_eq xa B hB := by
    rw [hT.transition_eq xa B hB]
    simp
  norm_le_one xa := by simpa using hT.norm_le_one xa
  integratedNormalization g hg hg01 := by
    have hv : (WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•(-μ) i : EuclideanSpace ℝ ι) =
        -(WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•μ i) := by
      ext i
      simp [VectorMeasure.integral_neg_vectorMeasure]
    rw [hv, norm_neg]
    exact hT.integratedNormalization g hg hg01

-- If some `T(· | x, a)` is a probability measure, negating changes both embeddings.
theorem neg_ne (hT : IsLowRankDecomposition T φ μ) (xa : S × A) [IsProbabilityMeasure (T xa)] :
    -φ ≠ φ ∧ -μ ≠ μ := by
  have h1 : ∑ i, φ xa i * μ i univ = 1 := by
    rw [← hT.transition_eq xa univ MeasurableSet.univ, probReal_univ]
  constructor
  · intro h
    have h0 : ∀ i, φ xa i = 0 := fun i => by
      have := congrArg (fun v : EuclideanSpace ℝ ι => v i) (congrFun h xa)
      simp only [Pi.neg_apply, PiLp.neg_apply] at this
      linarith
    simp [h0] at h1
  · intro h
    have h0 : ∀ i, μ i univ = 0 := fun i => by
      have := congrArg (fun σ : SignedMeasure S => σ univ) (congrFun h i)
      simp only [Pi.neg_apply, neg_apply] at this
      linarith
    simp [h0] at h1

/-- **Low-rank decompositions are not unique.** Let $S$ be a measurable space of states, $A$ a type
of actions and $\iota$ a finite type, and let $(\phi, \mu)$, with
$\phi : S \times A \to \mathbb{R}^\iota$ and $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures on
$S$, be a low-rank decomposition of a map $T$ that assigns to each pair $(x, a)$ a measure
$T(\cdot \mid x, a)$ on $S$ (`IsLowRankDecomposition`). Then:

1. for every linear isometry $U$ of $\mathbb{R}^\iota$ onto itself, an orthogonal map,
   $(U \circ \phi, U\mu)$ is a low-rank decomposition of $T$, where $U\mu$ are the signed measures
   $(U\mu)^{(i)} = \sum_j (U e_j)_i \, \mu^{(j)}$, for the standard basis vectors $e_j$, so that
   $(U\mu)(B) = U(\mu(B))$ for every set $B$ (`rotateMeasures`, `rotateMeasures_apply`);
2. in particular $(-\phi, -\mu)$, given by the orthogonal map $U = -1$ (`rotateMeasures_neg`), is a
   low-rank decomposition of $T$;
3. if $T(\cdot \mid x, a)$ is a probability measure for some pair $(x, a)$, then $-\phi \ne \phi$
   and $-\mu \ne \mu$, so $T$ has a second low-rank decomposition of the same dimension, with both
   embeddings changed.

Proof idea: $\langle U\phi(x, a), U\mu(B) \rangle = \langle \phi(x, a), \mu(B) \rangle$, $U$ keeps
the norm of $\phi(x, a)$, and the vector of integrals of $g$ against $U\mu$ is $U$ applied to that
against $\mu$. If $T(\cdot \mid x, a)$ is a probability measure, then
$\sum_i \phi(x, a)_i \, \mu^{(i)}(S) = 1$, so neither $\phi(x, a)$ nor $\mu$ is zero.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, whose embeddings are
only asserted to exist; the source does not state this result. -/
theorem not_unique [DecidableEq ι] (hT : IsLowRankDecomposition T φ μ) :
    (∀ U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      IsLowRankDecomposition T (fun xa => U (φ xa)) (rotateMeasures U μ)) ∧
    IsLowRankDecomposition T (-φ) (-μ) ∧
    ∀ xa, IsProbabilityMeasure (T xa) → -φ ≠ φ ∧ -μ ≠ μ :=
  ⟨hT.rotate, hT.neg, fun xa _ => hT.neg_ne xa⟩

end IsLowRankDecomposition

/-! ### Linear MDPs -/

-- For given signed measures `μ` and a vector `θ`, `IsLinearMDPStage P r φ μ θ` with features of
-- norm at most one and the integrated normalization of `μ` holds exactly when `(φ, μ)` is a
-- low-rank decomposition of `P`, `r = ⟪φ, θ⟫` and `‖θ‖ ≤ √|ι|`.
theorem isLinearMDPStage_and_integratedNormalization_iff {P : S × A → Measure S}
    {r : S × A → ℝ} {φ : S × A → EuclideanSpace ℝ ι} {μ : ι → SignedMeasure S}
    {θ : EuclideanSpace ℝ ι} :
    (IsLinearMDPStage P r φ μ θ ∧ (∀ xa, ‖φ xa‖ ≤ 1) ∧ IntegratedNormalization μ) ↔
      (IsLowRankDecomposition P φ μ ∧ (∀ xa, r xa = ⟪φ xa, θ⟫_ℝ) ∧
        ‖θ‖ ≤ √(Fintype.card ι)) :=
  ⟨fun ⟨hst, hφ, hμ⟩ => ⟨⟨hst.transition_eq, hφ, hμ⟩, hst.reward_eq, hst.norm_le⟩,
    fun ⟨hT, hr, hθ⟩ => ⟨⟨hT.transition_eq, hr, hT.integratedNormalization.norm_mass_le, hθ⟩,
      hT.norm_le_one, hT.integratedNormalization⟩⟩

/-- **Linear MDPs with the integrated normalization are low-rank MDPs.** Let $(P, r)$ be a linear
MDP with feature map $\phi : S \times A \to \mathbb{R}^\iota$ (`IsLinearMDP`), on a measurable state
space $S$ and a measurable action space $A$ with stages $h = 0, \dots, H - 1$, where $\iota$ is a
finite type with $d$ elements, and suppose that at every stage $h$ the signed measures $\mu_h$ and
the vector $\theta_h$ that represent the transitions and the rewards
(`IsLinearMDPStage`) can be chosen so that $\mu_h$ satisfies the integrated normalization
$\lVert \int_S g \, d\mu_h \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$
(`IntegratedNormalization`). Then the process is a low-rank MDP of dimension $d$
(`IsLowRankMDP`), and at every stage $(\phi, \mu_h)$ is a low-rank decomposition of $P_h$
(`IsLowRankDecomposition`): the feature map of the linear MDP is the first embedding of every stage.
`isLinearMDPStage_and_integratedNormalization_iff` relates the stages of the two notions.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 and Section 3, which
notes that the low-rank transition structure has been called the linear MDP by Jin et al., who
assume the feature maps known; C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient
Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Assumption A. -/
theorem IsLinearMDP.isLowRankMDP [MeasurableSpace A] {H : ℕ} {P : Fin H → Kernel (S × A) S}
    {r : Fin H → S × A → ℝ} {φ : S × A → EuclideanSpace ℝ ι} (hL : IsLinearMDP P r φ)
    (hμ : ∀ h, ∃ (μ : ι → SignedMeasure S) (θ : EuclideanSpace ℝ ι),
      IsLinearMDPStage (P h) (r h) φ μ θ ∧ IntegratedNormalization μ) :
    IsLowRankMDP P (Fintype.card ι) ∧ ∀ h, ∃ μ, IsLowRankDecomposition (P h) φ μ := by
  have hd : ∀ h, ∃ μ, IsLowRankDecomposition (P h) φ μ := fun h => by
    obtain ⟨μ, θ, hst, hN⟩ := hμ h
    exact ⟨μ, hst.transition_eq, hL.2.2.2.1, hN⟩
  refine ⟨fun h => admitsLowRankDecomposition_card_iff.2 ⟨hL.1 h, ?_⟩, hd⟩
  obtain ⟨μ, hμ'⟩ := hd h
  exact ⟨φ, μ, hμ'⟩

/-! ### Policies and accurate models -/

/-- **State-action distribution of a policy in an episodic MDP.** Consider an episodic Markov
decision process with a measurable state space $S$, a measurable action space $A$, transition
kernels $T_h$ from $S \times A$ to $S$ for the stages $h = 0, \dots, H - 1$, a fixed starting state
$x_0$ and a single available action $a_0$ at time $0$, and let $\pi$ be a policy, a kernel from $S$
to $A$ that gives the law $\pi(\cdot \mid x)$ of the action in each state $x$. The state-action
distribution $d^\pi_h$ of $\pi$ at stage $h \in \mathbb{N}$ is the measure on $S \times A$ defined
by $d^\pi_0 = \delta_{(x_0, a_0)}$ and, for $h < H$,

$$
d^\pi_{h+1} = \Big( \int T_h(\cdot \mid x, a) \, d^\pi_h(x, a) \Big) \otimes \pi ,
$$

the composition-product with $\pi$ of the measure $\int T_h(\cdot \mid x, a) \, d^\pi_h(x, a)$ on
$S$; it is $0$ for $h > H$. Mathlib's composition-product of a measure and a kernel is $0$ unless
both are s-finite, so the definition is meant for Markov kernels. When the $T_h$ and $\pi$ are
Markov kernels, $d^\pi_h$ is a probability measure for $h \le H$, executing $\pi$ generates
$x_{h+1} \sim T_h(\cdot \mid x_h, a_h)$ and $a_{h+1} \sim \pi(\cdot \mid x_{h+1})$, and $d^\pi_h$ is
the law of $(x_h, a_h)$; at $h = H$ it also draws an action in the last state $x_H$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2: trajectories
$(x_0, a_0, x_1, \dots, x_H)$ from a fixed starting state with a single action at time $0$ and
$x_{h+1} \sim T_h(\cdot \mid x_h, a_h)$, policies $\pi : \mathcal{X} \to \Delta(\mathcal{A})$, and
the expectations $\mathbb{E}[\cdot \mid \pi, \mathcal{M}]$ over the states and actions observed when
$\pi$ is executed. -/
noncomputable def stateActionLaw [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S)
    (x₀ : S) (a₀ : A) (π : Kernel S A) : ℕ → Measure (S × A)
  | 0 => Measure.dirac (x₀, a₀)
  | h + 1 => if hh : h < H then (T ⟨h, hh⟩ ∘ₘ stateActionLaw T x₀ a₀ π h) ⊗ₘ π else 0

theorem stateActionLaw_zero [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S) (x₀ : S)
    (a₀ : A) (π : Kernel S A) : stateActionLaw T x₀ a₀ π 0 = Measure.dirac (x₀, a₀) := rfl

theorem stateActionLaw_succ [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S) (x₀ : S)
    (a₀ : A) (π : Kernel S A) {h : ℕ} (hh : h < H) :
    stateActionLaw T x₀ a₀ π (h + 1) = (T ⟨h, hh⟩ ∘ₘ stateActionLaw T x₀ a₀ π h) ⊗ₘ π := by
  rw [stateActionLaw, dite_eq_left hh]

-- After the stage `H` the state-action distribution is `0`.
theorem stateActionLaw_eq_zero [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S)
    (x₀ : S) (a₀ : A) (π : Kernel S A) {h : ℕ} (hh : H < h) : stateActionLaw T x₀ a₀ π h = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [stateActionLaw, dite_eq_right (by omega)]

-- For Markov kernels, the state-action distributions of a policy at the stages `0, …, H` are
-- probability measures.
theorem isProbabilityMeasure_stateActionLaw [MeasurableSpace A] {H : ℕ}
    (T : Fin H → Kernel (S × A) S) [∀ h, IsMarkovKernel (T h)] (x₀ : S) (a₀ : A)
    (π : Kernel S A) [IsMarkovKernel π] :
    ∀ h, h ≤ H → IsProbabilityMeasure (stateActionLaw T x₀ a₀ π h)
  | 0, _ => by
    rw [stateActionLaw]
    infer_instance
  | h + 1, hh => by
    have := isProbabilityMeasure_stateActionLaw T x₀ a₀ π h (by omega)
    rw [stateActionLaw, dite_eq_left (by omega : h < H)]
    infer_instance

/-- **Uniformly accurate model of an episodic MDP.** Consider an episodic Markov decision process
with a measurable state space $S$, a measurable action space $A$, transition kernels $T_h$ for the
stages $h = 0, \dots, H - 1$, a fixed starting state $x_0$ and a single action $a_0$ at time $0$,
and a model given at every stage $h$ by embeddings $\hat\phi_h : S \times A \to \mathbb{R}^\iota$,
for a finite type $\iota$, and $\hat\mu_h = (\hat\mu^{(i)}_h)_{i \in \iota}$, signed measures on
$S$; its transition from $(x, a)$ is the signed measure
$\langle \hat\phi_h(x, a), \hat\mu_h(\cdot) \rangle = \sum_i \hat\phi_h(x, a)_i \, \hat\mu^{(i)}_h$.
The model is *uniformly $\varepsilon$-accurate* if

$$
\int \big\lVert \langle \hat\phi_h(x, a), \hat\mu_h(\cdot) \rangle - T_h(\cdot \mid x, a)
  \big\rVert_{\mathrm{TV}} \, d^\pi_h(dx, da) \le \varepsilon
$$

for every policy $\pi$, a Markov kernel from $S$ to $A$, and every stage $h$, where $d^\pi_h$ is the
state-action distribution of $\pi$ at stage $h$ (`stateActionLaw`) and
$\lVert \sigma - P \rVert_{\mathrm{TV}} = \sup_B \lvert \sigma(B) - P(B) \rvert$ is the total
variation distance, the supremum over the measurable sets $B \subseteq S$, with $P(B)$ the real
value of the measure ($0$ if it is infinite). The integral is the lower Lebesgue integral of a
function with values in $[0, \infty]$, and $\varepsilon$ enters through $\max(\varepsilon, 0)$, its
image in $[0, \infty]$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2, Eq. (1), the performance
criterion for a learned model $\hat{\mathcal{M}} = (\hat\phi_{0:H-1}, \hat\mu_{0:H-1})$, which does
not say how the total variation norm is normalized. -/
def IsUniformlyAccurateModel [MeasurableSpace A] {H : ℕ} (T : Fin H → Kernel (S × A) S) (x₀ : S)
    (a₀ : A) (φ : Fin H → S × A → EuclideanSpace ℝ ι) (μ : Fin H → ι → SignedMeasure S)
    (ε : ℝ) : Prop :=
  ∀ π : Kernel S A, IsMarkovKernel π → ∀ h : Fin H,
    ∫⁻ xa, (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, φ h xa i * μ h i B - (T h xa).real B‖ₑ)
      ∂(stateActionLaw T x₀ a₀ π h) ≤ ENNReal.ofReal ε

/-! ### The total variation distance -/

-- `sup_B |σ(B) - τ(B)| ≤ etvDist σ τ`, Mathlib's total variation distance.
private theorem iSup_eNorm_sub_le_etvDist (σ τ : SignedMeasure S) :
    ⨆ (B : Set S) (_ : MeasurableSet B), ‖σ B - τ B‖ₑ ≤ VectorMeasure.etvDist σ τ :=
  iSup₂_le fun B _ => by
    rw [VectorMeasure.etvDist, ← sub_apply]
    exact (VectorMeasure.eNorm_measure_le_variation _ B).trans (measure_mono (subset_univ B))

-- When the total masses agree, `2 sup_B |σ(B) - τ(B)| = etvDist σ τ`: a Hahn decomposition
-- `(i, iᶜ)` of `σ - τ` gives `etvDist σ τ = (σ - τ)(i) - (σ - τ)(iᶜ) = 2 (σ - τ)(i)`.
private theorem two_mul_iSup_eNorm_sub_eq_etvDist (σ τ : SignedMeasure S) (h : σ univ = τ univ) :
    2 * ⨆ (B : Set S) (_ : MeasurableSet B), ‖σ B - τ B‖ₑ = VectorMeasure.etvDist σ τ := by
  set ν := σ - τ with hν
  have hνB : ∀ B, σ B - τ B = ν B := fun B => (sub_apply σ τ B).symm
  simp_rw [hνB]
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := ν.toJordanDecomposition_spec
  set p := ν.toJordanDecomposition.posPart
  set n := ν.toJordanDecomposition.negPart
  have hp : p.real univ = ν i := by
    rw [hpos, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ MeasurableSet.univ, inter_univ]
  have hn : n.real univ = -ν iᶜ := by
    rw [hneg, SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl MeasurableSet.univ,
      inter_univ]
  have hsum : ν i + ν iᶜ = 0 := by
    have := ν.of_union disjoint_compl_right hi₁ hi₁.compl
    rw [union_compl_self] at this
    rw [← this, hν, sub_apply, h, sub_self]
  have hi0 : 0 ≤ ν i := hp ▸ measureReal_nonneg
  have hle : ∀ B, MeasurableSet B → |ν B| ≤ ν i := fun B hB => by
    rw [ν.apply_eq_posPart_real_sub_negPart_real hB, abs_le]
    have h1 : p.real B ≤ p.real univ := measureReal_mono (subset_univ B)
    have h2 : n.real B ≤ n.real univ := measureReal_mono (subset_univ B)
    have h3 : 0 ≤ p.real B := measureReal_nonneg
    have h4 : 0 ≤ n.real B := measureReal_nonneg
    constructor <;> linarith
  have hsup : ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ = ENNReal.ofReal (ν i) :=
    le_antisymm (iSup₂_le fun B hB => by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hle B hB))
      (le_iSup₂_of_le i hi₁ (by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hi0]))
  have hvar : VectorMeasure.etvDist σ τ = p univ + n univ := by
    rw [VectorMeasure.etvDist, ← hν, ← SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.totalVariation, add_apply]
  rw [hsup, hvar, ← ofReal_measureReal (measure_ne_top p univ),
    ← ofReal_measureReal (measure_ne_top n univ), hp, hn, show -ν iᶜ = ν i by linarith, two_mul]

-- Mathlib's total variation distance `etvDist` between the transition `∑ i, c i μ^{(i)}` of a
-- model and a finite measure `P` bounds `sup_B |∑ i, c i μ^{(i)}(B) - P(B)|`, and is twice it when
-- `P` is a probability measure and the model's transition has total mass one.
theorem iSup_eNorm_sum_sub_le_etvDist (P : Measure S) [IsFiniteMeasure P]
    (c : EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S) :
    (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) ≤
        VectorMeasure.etvDist (∑ i, c i • μ i) P.toSignedMeasure ∧
      (IsProbabilityMeasure P → ∑ i, c i * μ i univ = 1 →
        2 * (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) =
          VectorMeasure.etvDist (∑ i, c i • μ i) P.toSignedMeasure) := by
  have hB : ∀ B, MeasurableSet B →
      ‖∑ i, c i * μ i B - P.real B‖ₑ = ‖(∑ i, c i • μ i) B - P.toSignedMeasure B‖ₑ :=
    fun B hB => by simp [Measure.toSignedMeasure_apply_measurable hB]
  have hsup : (⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ) =
      ⨆ (B : Set S) (_ : MeasurableSet B), ‖(∑ i, c i • μ i) B - P.toSignedMeasure B‖ₑ :=
    iSup_congr fun B => iSup_congr fun hB' => hB B hB'
  refine ⟨hsup ▸ iSup_eNorm_sub_le_etvDist _ _, fun hP hc => ?_⟩
  rw [hsup, two_mul_iSup_eNorm_sub_eq_etvDist]
  simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, hc]

-- For Markov transition kernels, the condition of `IsUniformlyAccurateModel` with Mathlib's total
-- variation distance `etvDist` in place of `sup_B |σ(B) - P(B)|` implies it.
theorem IsUniformlyAccurateModel.of_lintegral_etvDist_le [MeasurableSpace A] {H : ℕ}
    {T : Fin H → Kernel (S × A) S} [∀ h, IsMarkovKernel (T h)] {x₀ : S} {a₀ : A}
    {φ : Fin H → S × A → EuclideanSpace ℝ ι} {μ : Fin H → ι → SignedMeasure S} {ε : ℝ}
    (hε : ∀ π : Kernel S A, IsMarkovKernel π → ∀ h : Fin H,
      ∫⁻ xa, VectorMeasure.etvDist (∑ i, φ h xa i • μ h i) (T h xa).toSignedMeasure
        ∂(stateActionLaw T x₀ a₀ π h) ≤ ENNReal.ofReal ε) :
    IsUniformlyAccurateModel T x₀ a₀ φ μ ε := fun π hπ h =>
  (lintegral_mono fun xa => (iSup_eNorm_sum_sub_le_etvDist (T h xa) (φ h xa) (μ h)).1).trans
    (hε π hπ h)

/-! ### Bellman backups under an accurate model -/

-- A measurable `g` with values in `[0, 1]` is integrable against every finite measure.
private theorem integrable_of_mem_Icc' (m : Measure S) [IsFiniteMeasure m] {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Integrable g m := by
  refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
  exact (hg01 x).2

-- The integral against a signed measure is the difference of the integrals against the two parts
-- of its Jordan decomposition.
private theorem integral_eq_posPart_sub_negPart (ν : SignedMeasure S) {g : S → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ᵛ x, g x ∂<•ν = ∫ x, g x ∂ν.toJordanDecomposition.posPart -
      ∫ x, g x ∂ν.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_of_mem_Icc' ν.toJordanDecomposition.posPart hg hg01
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      integrable_of_mem_Icc' ν.toJordanDecomposition.negPart hg hg01

-- For a measurable `g` with values in `[0, 1]`, `|∫ g dν| ≤ sup_B |ν(B)|`, the supremum over the
-- measurable sets: by a Hahn decomposition `(i, iᶜ)`, `ν(iᶜ) ≤ ∫ g dν ≤ ν(i)`.
private theorem eNorm_integral_le_iSup (ν : SignedMeasure S) {g : S → ℝ} (hg : Measurable g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ‖∫ᵛ x, g x ∂<•ν‖ₑ ≤ ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := ν.toJordanDecomposition_spec
  have hp : ν.toJordanDecomposition.posPart.real univ = ν i := by
    rw [hpos, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ MeasurableSet.univ, inter_univ]
  have hn : ν.toJordanDecomposition.negPart.real univ = -ν iᶜ := by
    rw [hneg, SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl MeasurableSet.univ,
      inter_univ]
  have hbound : ∀ m : Measure S, IsFiniteMeasure m →
      0 ≤ ∫ x, g x ∂m ∧ ∫ x, g x ∂m ≤ m.real univ := fun m _ =>
    ⟨integral_nonneg fun x => (hg01 x).1, by
      calc ∫ x, g x ∂m ≤ ∫ _x, (1 : ℝ) ∂m :=
            integral_mono (integrable_of_mem_Icc' m hg hg01) (integrable_const 1)
              fun x => (hg01 x).2
        _ = m.real univ := by simp⟩
  obtain ⟨hp0, hp1⟩ := hbound ν.toJordanDecomposition.posPart inferInstance
  obtain ⟨hn0, hn1⟩ := hbound ν.toJordanDecomposition.negPart inferInstance
  rw [integral_eq_posPart_sub_negPart ν hg hg01, Real.eNorm_eq_ofReal_abs]
  have habs : |∫ x, g x ∂ν.toJordanDecomposition.posPart -
      ∫ x, g x ∂ν.toJordanDecomposition.negPart| ≤ max |ν i| |ν iᶜ| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (ν iᶜ)
      have := le_max_right |ν i| |ν iᶜ|
      linarith
    · have := le_abs_self (ν i)
      have := le_max_left |ν i| |ν iᶜ|
      linarith
  calc ENNReal.ofReal |∫ x, g x ∂ν.toJordanDecomposition.posPart -
        ∫ x, g x ∂ν.toJordanDecomposition.negPart|
      ≤ ENNReal.ofReal (max |ν i| |ν iᶜ|) := ENNReal.ofReal_le_ofReal habs
    _ = max ‖ν i‖ₑ ‖ν iᶜ‖ₑ := by
      rw [ENNReal.ofReal_max, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    _ ≤ ⨆ (B : Set S) (_ : MeasurableSet B), ‖ν B‖ₑ :=
      max_le (le_iSup₂_of_le i hi₁ le_rfl) (le_iSup₂_of_le iᶜ hi₁.compl le_rfl)

-- For a measurable `V` with values in `[0, 1]` and `θ = ∫ V dμ`, the backup `⟪θ, c⟫` of `V` under
-- the transition `∑ i, c i μ^{(i)}` differs from its backup `∫ V dP` under a finite measure `P` by
-- at most `sup_B |∑ i, c i μ^{(i)}(B) - P(B)|`.
theorem eNorm_inner_sub_integral_le (P : Measure S) [IsFiniteMeasure P]
    (c : EuclideanSpace ℝ ι) (μ : ι → SignedMeasure S) {V : S → ℝ} (hV : Measurable V)
    (hV01 : ∀ x, V x ∈ Icc (0 : ℝ) 1) :
    ‖⟪(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι), c⟫_ℝ - ∫ x, V x ∂P‖ₑ ≤
      ⨆ (B : Set S) (_ : MeasurableSet B), ‖∑ i, c i * μ i B - P.real B‖ₑ := by
  set ν : SignedMeasure S := ∑ i, c i • μ i - P.toSignedMeasure with hν
  have hνB : ∀ B, MeasurableSet B → ν B = ∑ i, c i * μ i B - P.real B := fun B hB => by
    simp [ν, Measure.toSignedMeasure_apply_measurable hB]
  have heq : ⟪(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ i : EuclideanSpace ℝ ι), c⟫_ℝ -
      ∫ x, V x ∂P = ∫ᵛ x, V x ∂<•ν := by
    rw [hν, VectorMeasure.integral_sub_vectorMeasure (integrable_of_mem_Icc _ hV hV01)
      (integrable_of_mem_Icc _ hV hV01), integral_sum_smul μ c hV hV01,
      VectorMeasure.integral_toSignedMeasure, inner_eq_sum_mul]
    simp [mul_comm]
  rw [heq]
  exact (eNorm_integral_le_iSup ν hV hV01).trans (iSup₂_mono fun B hB => by rw [hνB B hB])

/-- **Accurate low-rank models make Bellman backups approximately linear.** Consider an episodic
Markov decision process with a measurable state space $S$, a measurable action space $A$, Markov
transition kernels $T_h$ for the stages $h = 0, \dots, H - 1$, a fixed starting state $x_0$ and a
single action $a_0$ at time $0$, and a uniformly $\varepsilon$-accurate model with embeddings
$\hat\phi_h : S \times A \to \mathbb{R}^\iota$ and $\hat\mu_h$, vectors of signed measures on $S$
(`IsUniformlyAccurateModel`). Then for every stage $h$ and every measurable $V : S \to [0, 1]$,
the vector $\theta_h = \int_S V \, d\hat\mu_h \in \mathbb{R}^\iota$, whose coordinates are the
integrals $\int_S V \, d\hat\mu^{(i)}_h$, satisfies, for every policy $\pi$, a Markov kernel from
$S$ to $A$,

$$
\int \Big\lvert \langle \theta_h, \hat\phi_h(x, a) \rangle
  - \int_S V(x') \, T_h(dx' \mid x, a) \Big\rvert \, d^\pi_h(dx, da) \le \varepsilon ,
$$

where $d^\pi_h$ is the state-action distribution of $\pi$ at stage $h$ (`stateActionLaw`),
$\int_S V(x') \, T_h(dx' \mid x, a)$ is the Bellman backup $\mathbb{E}[V(x_{h+1}) \mid x_h = x,
a_h = a]$ of $V$, and the outer integral is the lower Lebesgue integral of a function with values in
$[0, \infty]$, with $\varepsilon$ read as $\max(\varepsilon, 0)$, as in `IsUniformlyAccurateModel`.
The vector $\theta_h$ does not depend on $\pi$, so the bound holds for the maximum over the
policies, which is Lemma 1 with this $\theta_h$.

Proof idea: $\langle \theta_h, \hat\phi_h(x, a) \rangle$ is the integral of $V$ against the model's
transition $\sum_i \hat\phi_h(x, a)_i \, \hat\mu^{(i)}_h$, and $\lvert \int V \, d\nu \rvert \le
\sup_B \lvert \nu(B) \rvert$ for every finite signed measure $\nu$, by a Hahn decomposition of
$\nu$, since $V$ takes values in $[0, 1]$; so the error at $(x, a)$ is at most the total variation
distance between the model's transition and $T_h(\cdot \mid x, a)$ (`eNorm_inner_sub_integral_le`),
whose integral is at most $\varepsilon$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Lemma 1 and its proof in
Appendix A.1, which takes this $\theta_h$. -/
theorem IsUniformlyAccurateModel.lintegral_backup_error_le [MeasurableSpace A] {H : ℕ}
    {T : Fin H → Kernel (S × A) S} [∀ h, IsMarkovKernel (T h)] {x₀ : S} {a₀ : A}
    {φ : Fin H → S × A → EuclideanSpace ℝ ι} {μ : Fin H → ι → SignedMeasure S} {ε : ℝ}
    (hM : IsUniformlyAccurateModel T x₀ a₀ φ μ ε) (h : Fin H) {V : S → ℝ} (hV : Measurable V)
    (hV01 : ∀ x, V x ∈ Icc (0 : ℝ) 1) :
    ∀ π : Kernel S A, IsMarkovKernel π →
      ∫⁻ xa, ‖⟪(WithLp.toLp 2 fun i => ∫ᵛ x, V x ∂<•μ h i : EuclideanSpace ℝ ι), φ h xa⟫_ℝ -
        ∫ x, V x ∂(T h xa)‖ₑ ∂(stateActionLaw T x₀ a₀ π h) ≤ ENNReal.ofReal ε := fun π hπ =>
  (lintegral_mono fun xa => eNorm_inner_sub_integral_le (T h xa) (φ h xa) (μ h) hV hV01).trans
    (hM π hπ h)

end Cslib.Algorithms.Lean.MarkovDecision
