/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Agreement-coupled categorical distributions

Fix a finite linearly ordered set `ι` of coordinates and a finite set `α` of labels. Given a
weight vector `π k : α → ℝ` for every coordinate `k` and a coupling parameter `φ k l` for every
pair of coordinates `k < l`, the agreement-coupled law of a labelling `c : ι → α` gives `c` the
unnormalized weight `∏ k, π k (c k) * ∏_{k < l} (1 + φ k l * 𝟙[c k = c l])` and divides by the
total weight of all labellings. With zero couplings it is the law of independent categorical
labels; a positive coupling `φ k l` raises the weight of the labellings with `c k = c l`.

## Main definitions

* `agreementFactor φ c`: the product `∏_{k < l} (1 + φ k l * 𝟙[c k = c l])`.
* `agreementWeight π φ c`, `agreementNormalizer π φ` and `agreementProb π φ c`: the unnormalized
  weight of a labelling, the total weight of all labellings and their quotient.
* `categoricalMeasure p`: the measure `∑ a, p a • δ_a` of a weight vector `p`, with negative
  weights read as `0`.
* `agreementLaw π φ`: the measure `∑ c, agreementProb π φ c • δ_c` on labellings, with negative
  values read as `0`.

## Main results

* `one_le_agreementFactor` and `agreementWeight_nonneg`: for nonnegative couplings every
  agreement factor is at least `1`, and for nonnegative weights and couplings every weight is
  nonnegative.
* `agreementLaw_apply`, `agreementLaw_singleton`, `categoricalMeasure_singleton`: the masses of
  sets and points; `isFiniteMeasure_categoricalMeasure` and
  `isProbabilityMeasure_categoricalMeasure` (for nonnegative weights summing to `1`).
* `measurable_agreementProb`: each probability depends measurably on `(π, φ)`.
* `agreementNormalizer_zero`, `agreementProb_zero`, `agreementLaw_zero` and
  `iIndepFun_agreementLaw_zero`: when every `π k` sums to `1` and all couplings are zero, the
  normalizer is `1` and the probability of `c` is `∏ k, π k (c k)`; if moreover every `π k` has
  nonnegative entries, the law is the product of the categorical laws
  `categoricalMeasure (π k)`, so the coordinates `c k` are independent.
* Two coordinates (`ι = Fin 2`), with `s = ∑ a, π 0 a * π 1 a`: `agreementFactor_fin_two` gives
  the factor `1 + φ 0 1 * 𝟙[c 0 = c 1]`; by `agreementWeight_fin_two_of_eq` and
  `agreementWeight_fin_two_of_ne` a labelling with `c 0 = c 1` has its weight multiplied by
  `1 + φ 0 1` relative to zero coupling and any other labelling keeps its weight.
* `agreementNormalizer_fin_two`: for two coordinates whose `π 0` and `π 1` sum to `1`, the
  normalizer is `1 + φ 0 1 * s`.
* `agreementLaw_agree_fin_two`: when moreover `π 0`, `π 1` have nonnegative entries and
  `0 ≤ φ 0 1`, the probability of `c 0 = c 1` is `(1 + φ 0 1) * s / (1 + φ 0 1 * s)`.
* Under the same hypotheses this probability is non-decreasing in `φ 0 1`
  (`agreementLaw_agree_fin_two_mono`), equals `s` at zero coupling
  (`agreementLaw_agree_fin_two_zero`) and, when `0 < s`, tends to `1` as a common coupling
  tends to infinity (`tendsto_agreementLaw_agree_fin_two`).

## References

* P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, *Bayesian correlated
  clustering to integrate multiple datasets*, Bioinformatics 28 (2012) 3290–3297,
  Sections 2.1–2.2, Eqs. (2)–(3).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Weights and laws -/

/-- **Pairwise agreement factor of a labelling.** For a finite linearly ordered index set
$\iota$, coupling parameters $\varphi_{kl} \in \mathbb{R}$ and a labelling $c : \iota \to \alpha$,
the agreement factor is $\prod_{k < l} (1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$, the product over
all pairs $k < l$ of coordinates. Only the entries $\varphi_{kl}$ with $k < l$ enter.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def agreementFactor {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    (φ : ι → ι → ℝ) (c : ι → α) : ℝ :=
  ∏ k, ∏ l ∈ univ.filter (fun l => k < l), (1 + φ k l * if c k = c l then 1 else 0)

/-- **Agreement-coupled weight of a labelling.** For weight vectors $\pi_k : \alpha \to \mathbb{R}$,
coupling parameters $\varphi_{kl}$ and a labelling $c : \iota \to \alpha$, the weight is
$\prod_k \pi_k(c_k) \cdot \prod_{k < l} (1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def agreementWeight {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    (π : ι → α → ℝ) (φ : ι → ι → ℝ) (c : ι → α) : ℝ :=
  (∏ k, π k (c k)) * agreementFactor φ c

/-- **Normalizing constant of the agreement-coupled weights.** The sum
$Z(\pi, \varphi) = \sum_{c : \iota \to \alpha} \prod_k \pi_k(c_k) \prod_{k < l}
(1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$ of the agreement-coupled weights over all labellings.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def agreementNormalizer {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] (π : ι → α → ℝ) (φ : ι → ι → ℝ) : ℝ :=
  ∑ c : ι → α, agreementWeight π φ c

/-- **Agreement-coupled probability of a labelling.** The quotient of the agreement-coupled
weight of $c$ by the normalizing constant $Z(\pi, \varphi)$, with the Lean convention
$x / 0 = 0$ when $Z(\pi, \varphi) = 0$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def agreementProb {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] (π : ι → α → ℝ) (φ : ι → ι → ℝ) (c : ι → α) : ℝ :=
  agreementWeight π φ c / agreementNormalizer π φ

/-- **Categorical measure of a weight vector.** For a finite set $\alpha$ and
$p : \alpha \to \mathbb{R}$, the measure $\sum_a p_a^+ \, \delta_a$ on $\alpha$, where
$p_a^+ = \max(p_a, 0)$ is read in $[0, \infty]$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
noncomputable def categoricalMeasure {α : Type*} [MeasurableSpace α] [Fintype α]
    (p : α → ℝ) : Measure α :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

/-- **Agreement-coupled law of labellings.** The measure
$\sum_{c : \iota \to \alpha} q_c^+ \, \delta_c$ on labellings, where $q_c$ is the
agreement-coupled probability of $c$ and $q_c^+ = \max(q_c, 0)$ is read in $[0, \infty]$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def agreementLaw {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] (π : ι → α → ℝ) (φ : ι → ι → ℝ) : Measure (ι → α) :=
  ∑ c : ι → α, ENNReal.ofReal (agreementProb π φ c) • Measure.dirac c

/-! ### Basic properties -/

/-- **Zero couplings give agreement factor one.** For every labelling $c$, the agreement factor
with all couplings $\varphi_{kl} = 0$ equals $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
@[simp] theorem agreementFactor_zero {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    (c : ι → α) : agreementFactor (0 : ι → ι → ℝ) c = 1 := by
  simp [agreementFactor]

/-- **Agreement factors are at least one.** If every coupling $\varphi_{kl}$ is nonnegative,
then for every labelling $c$ the agreement factor
$\prod_{k < l} (1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$ is at least $1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem one_le_agreementFactor {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    {φ : ι → ι → ℝ} (hφ : ∀ k l, 0 ≤ φ k l) (c : ι → α) : 1 ≤ agreementFactor φ c := by
  have h1 : ∀ k l, (1 : ℝ) ≤ 1 + φ k l * if c k = c l then 1 else 0 := fun k l => by
    split_ifs <;> simp [hφ k l]
  exact Finset.one_le_prod₀ fun k _ => Finset.one_le_prod₀ fun l _ => h1 k l

/-- **Agreement-coupled weights are nonnegative.** If every weight $\pi_k(a)$ and every coupling
$\varphi_{kl}$ is nonnegative, then every agreement-coupled weight is nonnegative.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementWeight_nonneg {ι α : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    {π : ι → α → ℝ} {φ : ι → ι → ℝ} (hπ : ∀ k a, 0 ≤ π k a) (hφ : ∀ k l, 0 ≤ φ k l)
    (c : ι → α) : 0 ≤ agreementWeight π φ c :=
  mul_nonneg (prod_nonneg fun k _ => hπ k (c k)) (zero_le_one.trans (one_le_agreementFactor hφ c))

/-- **Value of the agreement-coupled law on a set.** For every set $A$ of labellings, the
agreement-coupled law gives $A$ the mass $\sum_{c \in A} q_c^+$, where $q_c$ is the
agreement-coupled probability of $c$ and $q_c^+ = \max(q_c, 0)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_apply {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (π : ι → α → ℝ) (φ : ι → ι → ℝ)
    (A : Set (ι → α)) [DecidablePred (· ∈ A)] :
    agreementLaw π φ A = ∑ c ∈ univ.filter (· ∈ A), ENNReal.ofReal (agreementProb π φ c) := by
  rw [sum_filter]
  simp [agreementLaw, Measure.dirac_apply, Set.indicator_apply]

/-- **Value of the agreement-coupled law at a labelling.** For every labelling $c$, the
agreement-coupled law gives $\{c\}$ the mass $q_c^+ = \max(q_c, 0)$, where $q_c$ is the
agreement-coupled probability of $c$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_singleton {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (π : ι → α → ℝ)
    (φ : ι → ι → ℝ) (c : ι → α) :
    agreementLaw π φ {c} = ENNReal.ofReal (agreementProb π φ c) := by
  classical
  simp [agreementLaw, Set.indicator_apply]

/-- **Value of a categorical measure at a label.** For every weight vector $p$ and label $a$,
the categorical measure gives $\{a\}$ the mass $p_a^+ = \max(p_a, 0)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem categoricalMeasure_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (p : α → ℝ) (a : α) :
    categoricalMeasure p {a} = ENNReal.ofReal (p a) := by
  classical
  simp [categoricalMeasure, Set.indicator_apply]

/-- **Categorical measures are finite.** For every weight vector $p$ on a finite set, the
categorical measure $\sum_a p_a^+ \, \delta_a$ is a finite measure.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem isFiniteMeasure_categoricalMeasure {α : Type*} [MeasurableSpace α] [Fintype α]
    (p : α → ℝ) : IsFiniteMeasure (categoricalMeasure p) := by
  refine ⟨?_⟩
  simp [categoricalMeasure, ENNReal.sum_lt_top]

/-- **Categorical measures of probability vectors are probability measures.** If the weights
$p_a$ are nonnegative and sum to $1$, then the categorical measure
$\sum_a p_a \, \delta_a$ is a probability measure.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem isProbabilityMeasure_categoricalMeasure {α : Type*} [MeasurableSpace α] [Fintype α]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) :
    IsProbabilityMeasure (categoricalMeasure p) := by
  refine ⟨?_⟩
  have h : categoricalMeasure p Set.univ = ∑ a, ENNReal.ofReal (p a) := by
    simp [categoricalMeasure]
  rw [h, ← ENNReal.ofReal_sum_of_nonneg fun a _ => hp0 a, hp, ENNReal.ofReal_one]

/-- **Agreement-coupled probabilities depend measurably on the parameters.** For every
labelling $c$, the map $(\pi, \varphi) \mapsto$ (agreement-coupled probability of $c$) is
measurable on $\mathbb{R}^{\iota \times \alpha} \times \mathbb{R}^{\iota \times \iota}$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem measurable_agreementProb {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] (c : ι → α) :
    Measurable fun p : (ι → α → ℝ) × (ι → ι → ℝ) => agreementProb p.1 p.2 c := by
  unfold agreementProb agreementNormalizer agreementWeight agreementFactor
  fun_prop

/-! ### Zero couplings: independent coordinates -/

/-- **Normalizer at zero coupling.** If every weight vector $\pi_k$ sums to $1$, then with all
couplings zero the normalizing constant is $\sum_c \prod_k \pi_k(c_k) = \prod_k \sum_a \pi_k(a)
= 1$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementNormalizer_zero {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] {π : ι → α → ℝ} (hπ : ∀ k, ∑ a, π k a = 1) :
    agreementNormalizer π 0 = 1 := by
  simp only [agreementNormalizer, agreementWeight, agreementFactor_zero, mul_one]
  rw [← Fintype.prod_sum π]
  simp [hπ]

/-- **Probabilities at zero coupling.** If every weight vector $\pi_k$ sums to $1$, then with all
couplings zero the agreement-coupled probability of a labelling $c$ is $\prod_k \pi_k(c_k)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementProb_zero {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] {π : ι → α → ℝ} (hπ : ∀ k, ∑ a, π k a = 1) (c : ι → α) :
    agreementProb π 0 c = ∏ k, π k (c k) := by
  rw [agreementProb, agreementNormalizer_zero hπ, div_one, agreementWeight, agreementFactor_zero,
    mul_one]

/-- **Zero couplings give the product of categorical laws.** If every weight vector $\pi_k$ has
nonnegative entries summing to $1$, then with all couplings zero the agreement-coupled law of
labellings is the product measure $\bigotimes_k \mathrm{Cat}(\pi_k)$ of the categorical laws of
the coordinates.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementLaw_zero {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : ι → α → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (hπ : ∀ k, ∑ a, π k a = 1) :
    agreementLaw π 0 = Measure.pi fun k => categoricalMeasure (π k) := by
  have : ∀ k, IsFiniteMeasure (categoricalMeasure (π k)) := fun k =>
    isFiniteMeasure_categoricalMeasure (π k)
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.pi_singleton, agreementLaw_singleton]
  simp only [categoricalMeasure_singleton, agreementProb_zero hπ]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => hπ0 k (c k)]

/-- **Zero couplings make the coordinates independent.** If every weight vector $\pi_k$ has
nonnegative entries summing to $1$, then with all couplings zero the coordinate labels
$c \mapsto c_k$ are mutually independent under the agreement-coupled law.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem iIndepFun_agreementLaw_zero {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {π : ι → α → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (hπ : ∀ k, ∑ a, π k a = 1) :
    iIndepFun (fun k (c : ι → α) => c k) (agreementLaw π 0) := by
  have : ∀ k, IsProbabilityMeasure (categoricalMeasure (π k)) := fun k =>
    isProbabilityMeasure_categoricalMeasure (hπ0 k) (hπ k)
  rw [agreementLaw_zero hπ0 hπ]
  exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

/-! ### Two coordinates -/

private theorem sum_fin_two_apply {α M : Type*} [Fintype α] [AddCommMonoid M]
    (g : α → α → M) : ∑ c : Fin 2 → α, g (c 0) (c 1) = ∑ a, ∑ b, g a b := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  simp [piFinTwoEquiv_symm_apply]

/-- **Agreement factor for two coordinates.** For $\iota = \{0, 1\}$, the agreement factor of a
labelling $c$ is $1 + \varphi_{01} \mathbf{1}[c_0 = c_1]$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementFactor_fin_two {α : Type*} [DecidableEq α] (φ : Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → α) : agreementFactor φ c = 1 + φ 0 1 * if c 0 = c 1 then 1 else 0 := by
  simp only [agreementFactor, prod_filter, Fin.prod_univ_two]
  simp

/-- **Agreeing labellings are up-weighted by the coupling.** For two coordinates and a labelling
with $c_0 = c_1$, the agreement-coupled weight is $1 + \varphi_{01}$ times the weight with zero
coupling, $\pi_0(c_0) \pi_1(c_1)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementWeight_fin_two_of_eq {α : Type*} [DecidableEq α] (π : Fin 2 → α → ℝ)
    (φ : Fin 2 → Fin 2 → ℝ) {c : Fin 2 → α} (h : c 0 = c 1) :
    agreementWeight π φ c = (1 + φ 0 1) * agreementWeight π 0 c := by
  have hi : (if c 0 = c 1 then (1 : ℝ) else 0) = 1 := by simp [h]
  rw [agreementWeight, agreementWeight, agreementFactor_fin_two, agreementFactor_zero, hi]
  ring

/-- **Disagreeing labellings keep their weight.** For two coordinates and a labelling with
$c_0 \ne c_1$, the agreement-coupled weight equals the weight with zero coupling,
$\pi_0(c_0) \pi_1(c_1)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementWeight_fin_two_of_ne {α : Type*} [DecidableEq α] (π : Fin 2 → α → ℝ)
    (φ : Fin 2 → Fin 2 → ℝ) {c : Fin 2 → α} (h : c 0 ≠ c 1) :
    agreementWeight π φ c = agreementWeight π 0 c := by
  have hi : (if c 0 = c 1 then (1 : ℝ) else 0) = 0 := by simp [h]
  rw [agreementWeight, agreementWeight, agreementFactor_fin_two, agreementFactor_zero, hi]
  ring

private theorem sum_agree_weight_fin_two {α : Type*} [Fintype α] [DecidableEq α]
    (π : Fin 2 → α → ℝ) (φ : Fin 2 → Fin 2 → ℝ) :
    ∑ c ∈ univ.filter (fun c : Fin 2 → α => c 0 = c 1), agreementWeight π φ c =
      (1 + φ 0 1) * ∑ a, π 0 a * π 1 a := by
  rw [sum_filter]
  have key : ∀ c : Fin 2 → α, (if c 0 = c 1 then agreementWeight π φ c else 0) =
      (1 + φ 0 1) * (if c 0 = c 1 then π 0 (c 0) * π 1 (c 1) else 0) := by
    intro c
    split_ifs with h
    · rw [agreementWeight_fin_two_of_eq π φ h, agreementWeight, agreementFactor_zero, mul_one,
        Fin.prod_univ_two]
    · ring
  simp only [key, ← mul_sum]
  rw [sum_fin_two_apply (fun a b => if a = b then π 0 a * π 1 b else 0)]
  simp

/-- **Normalizing constant for two coordinates.** For two coordinates whose weight vectors
$\pi_0, \pi_1$ each sum to $1$, the normalizing constant is $1 + \varphi_{01} s$ with
$s = \sum_a \pi_0(a) \pi_1(a)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementNormalizer_fin_two {α : Type*} [Fintype α] [DecidableEq α]
    {π : Fin 2 → α → ℝ} (φ : Fin 2 → Fin 2 → ℝ) (h0 : ∑ a, π 0 a = 1) (h1 : ∑ a, π 1 a = 1) :
    agreementNormalizer π φ = 1 + φ 0 1 * ∑ a, π 0 a * π 1 a := by
  have key : ∀ c : Fin 2 → α, agreementWeight π φ c =
      π 0 (c 0) * π 1 (c 1) + φ 0 1 * (if c 0 = c 1 then π 0 (c 0) * π 1 (c 1) else 0) := by
    intro c
    rw [agreementWeight, agreementFactor_fin_two, Fin.prod_univ_two]
    split_ifs <;> ring
  rw [agreementNormalizer]
  simp only [key, sum_add_distrib, ← mul_sum]
  rw [sum_fin_two_apply (fun a b => π 0 a * π 1 b),
    sum_fin_two_apply (fun a b => if a = b then π 0 a * π 1 b else 0)]
  simp [← sum_mul_sum, h0, h1]

private theorem agree_sum_le_one {α : Type*} [Fintype α] {π : Fin 2 → α → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (h1 : ∑ a, π 1 a = 1) (h0 : ∑ a, π 0 a = 1) :
    ∑ a, π 0 a * π 1 a ≤ 1 := by
  calc ∑ a, π 0 a * π 1 a ≤ ∑ a, π 0 a * 1 := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hπ0 0 a)
        rw [← h1]
        exact single_le_sum (fun b _ => hπ0 1 b) (mem_univ a)
    _ = 1 := by simp [h0]

/-- **Probability of agreement for two coordinates.** For two coordinates whose weight vectors
$\pi_0, \pi_1$ have nonnegative entries summing to $1$, and a coupling $\varphi_{01} \ge 0$, the
agreement-coupled law gives the event $c_0 = c_1$ probability
$(1 + \varphi_{01}) s / (1 + \varphi_{01} s)$, where $s = \sum_a \pi_0(a) \pi_1(a)$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementLaw_agree_fin_two {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {π : Fin 2 → α → ℝ} {φ : Fin 2 → Fin 2 → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (h0 : ∑ a, π 0 a = 1) (h1 : ∑ a, π 1 a = 1) (hφ : 0 ≤ φ 0 1) :
    agreementLaw π φ {c | c 0 = c 1} =
      ENNReal.ofReal ((1 + φ 0 1) * (∑ a, π 0 a * π 1 a) / (1 + φ 0 1 * ∑ a, π 0 a * π 1 a)) := by
  have hZ : 0 ≤ agreementNormalizer π φ := by
    rw [agreementNormalizer_fin_two φ h0 h1]
    have : 0 ≤ ∑ a, π 0 a * π 1 a := sum_nonneg fun a _ => mul_nonneg (hπ0 0 a) (hπ0 1 a)
    positivity
  have hw : ∀ c : Fin 2 → α, 0 ≤ agreementWeight π φ c := fun c => by
    rw [agreementWeight, agreementFactor_fin_two, Fin.prod_univ_two]
    have := mul_nonneg (hπ0 0 (c 0)) (hπ0 1 (c 1))
    split_ifs <;> nlinarith
  have hset : univ.filter (· ∈ {c : Fin 2 → α | c 0 = c 1}) =
      univ.filter (fun c : Fin 2 → α => c 0 = c 1) := by
    ext; simp
  rw [agreementLaw_apply, hset]
  simp only [agreementProb]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => div_nonneg (hw c) hZ]
  congr 1
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_agree_weight_fin_two, agreementNormalizer_fin_two φ h0 h1]

/-- **Probability of agreement at zero coupling.** For two coordinates whose weight vectors
$\pi_0, \pi_1$ have nonnegative entries summing to $1$, with zero coupling the event $c_0 = c_1$
has probability $s = \sum_a \pi_0(a) \pi_1(a)$, the chance of agreement of independent labels.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementLaw_agree_fin_two_zero {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : Fin 2 → α → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (h0 : ∑ a, π 0 a = 1) (h1 : ∑ a, π 1 a = 1) :
    agreementLaw π 0 {c | c 0 = c 1} = ENNReal.ofReal (∑ a, π 0 a * π 1 a) := by
  rw [agreementLaw_agree_fin_two hπ0 h0 h1 le_rfl]
  simp

/-- **Probability of agreement is non-decreasing in the coupling.** For two coordinates whose
weight vectors $\pi_0, \pi_1$ have nonnegative entries summing to $1$, and couplings
$0 \le \varphi_{01} \le \varphi'_{01}$, the probability of $c_0 = c_1$ under coupling
$\varphi$ is at most its probability under coupling $\varphi'$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem agreementLaw_agree_fin_two_mono {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : Fin 2 → α → ℝ}
    {φ φ' : Fin 2 → Fin 2 → ℝ} (hπ0 : ∀ k a, 0 ≤ π k a) (h0 : ∑ a, π 0 a = 1)
    (h1 : ∑ a, π 1 a = 1) (hφ : 0 ≤ φ 0 1) (hφφ' : φ 0 1 ≤ φ' 0 1) :
    agreementLaw π φ {c | c 0 = c 1} ≤ agreementLaw π φ' {c | c 0 = c 1} := by
  rw [agreementLaw_agree_fin_two hπ0 h0 h1 hφ,
    agreementLaw_agree_fin_two hπ0 h0 h1 (hφ.trans hφφ')]
  refine ENNReal.ofReal_le_ofReal ?_
  set s := ∑ a, π 0 a * π 1 a
  have hs : 0 ≤ s := sum_nonneg fun a _ => mul_nonneg (hπ0 0 a) (hπ0 1 a)
  have hs1 : s ≤ 1 := agree_sum_le_one hπ0 h1 h0
  have hφ' : 0 ≤ φ' 0 1 := hφ.trans hφφ'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hs (sub_nonneg.2 hφφ')) (sub_nonneg.2 hs1)]

/-- **Probability of agreement tends to one under strong coupling.** For two coordinates whose
weight vectors $\pi_0, \pi_1$ have nonnegative entries summing to $1$ and whose chance of
agreement $s = \sum_a \pi_0(a) \pi_1(a)$ is positive, the probability of $c_0 = c_1$ under the
constant coupling $\varphi_{kl} = t$ tends to $1$ as $t \to \infty$.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem tendsto_agreementLaw_agree_fin_two {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : Fin 2 → α → ℝ}
    (hπ0 : ∀ k a, 0 ≤ π k a) (h0 : ∑ a, π 0 a = 1) (h1 : ∑ a, π 1 a = 1)
    (hs : 0 < ∑ a, π 0 a * π 1 a) :
    Tendsto (fun t : ℝ => (agreementLaw π fun _ _ => t).real {c | c 0 = c 1}) atTop (𝓝 1) := by
  set s := ∑ a, π 0 a * π 1 a with hs_def
  have hlim : Tendsto (fun t : ℝ => 1 - (1 - s) / (1 + t * s)) atTop (𝓝 1) := by
    have hden : Tendsto (fun t : ℝ => 1 + t * s) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_mul_const hs)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hden)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hpos : 0 < 1 + t * s := by positivity
  rw [measureReal_def, agreementLaw_agree_fin_two hπ0 h0 h1 ht, ENNReal.toReal_ofReal]
  · rw [← hs_def]
    field_simp
    ring
  · positivity

end ProbabilityTheory
