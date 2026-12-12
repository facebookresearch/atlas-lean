/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.LaiRobbins
public import CSLibExt.MachineLearning.KLUCB.Basic
public import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Lai–Robbins lower bound for interior Bernoulli arms

The class `bernoulliClass` holds the reward laws on $\mathbb{R}$ that pay $1$ with probability $q$
and $0$ otherwise, for $0 < q < 1$. For a policy that is consistent over the bandits whose arms
all have laws in this class, and for a bandit of the class with success probabilities
$p_1, \dots, p_k$ and largest success probability $\mu^*$, every suboptimal arm $i$ is pulled at
least about $\log n / d(p_i, \mu^*)$ times in expectation, where $d$ is the binary relative
entropy, and the regret grows at least like $\sum_i (\mu^* - p_i) \log n / d(p_i, \mu^*)$. A
policy whose expected pull counts of the suboptimal arms are at most of this order on every
bandit of the class is consistent over it, and its expected pull counts and regret, divided by
$\log n$, converge to these coefficients.

## Main definitions

* `bernoulliClass`: the laws $\mathrm{Ber}(1, 0, q)$ on $\mathbb{R}$ with $0 < q < 1$.

## Main statements

* `dInf_bernoulliClass_le`: the infimum of $\mathrm{KL}(\mathrm{Ber}(1, 0, \mu), P')$
  over the laws $P'$ of the class with mean larger than $\mu^*$ is at most $d(\mu, \mu^*)$.
* `dInf_bernoulliClass`: for $\mu \le \mu^*$, this infimum is $d(\mu, \mu^*)$.
* `le_liminf_div_log_of_isConsistent`: the lower bounds on the lower limits of
  $\mathbb{E}[T_i(n)] / \log n$ and $R_n / \log n$, in $[0, \infty]$.
* `eventually_le_of_isConsistent`: the same lower bounds, as eventual real inequalities.
* `isConsistent_of_eventually_le`: logarithmic bounds on the expected pull counts of the
  suboptimal arms, on every bandit of the class, give consistency over the class.
* `tendsto_div_log_of_eventually_le`: matching upper bounds give the limits of
  $\mathbb{E}[T_i(n)] / \log n$ and $R_n / \log n$.

## Conventions

Arms are indexed by `Fin k`, as in `CSLibExt.MachineLearning.Bandit.CanonicalModel`. The binary
relative entropy is `MathlibExt.InformationTheory.binaryRelativeEntropy`, in $[0, \infty]$; it is
finite and positive at the pairs used here. Real quotients by $\log n$ follow Lean's convention
$x / 0 = 0$ at $n \le 1$, which does not affect the limits.

## References

* A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
  Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
  https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf: Section 1, equations (1) and
  (2), p. 360 (the lower bound of Lai and Robbins and of Burnetas and Katehakis), Section 2,
  p. 362 (the Bernoulli divergence $d$), Section 3, Theorems 1 and 2, p. 363, and Corollary 3,
  pp. 363–364.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology Asymptotics
open InformationTheory (klDiv)
open scoped ENNReal
open Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory (binaryRelativeEntropy)

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-- **Interior Bernoulli reward laws.** The set of the probability measures on $\mathbb{R}$ that
put mass $q$ on $1$ and mass $1 - q$ on $0$, for some $q$ with $0 < q < 1$.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 3,
Corollary 3, pp. 363–364 (Bernoulli reward distributions, with any success probabilities in
$[0, 1]$); the restriction to success probabilities in $(0, 1)$ is made here. -/
noncomputable def bernoulliClass : Set (Measure ℝ) :=
  (fun q : unitInterval ↦ bernoulliMeasure (1 : ℝ) 0 q) '' Set.Ioo 0 1

private theorem mem_bernoulliClass {q : unitInterval} (hq : q ∈ Set.Ioo 0 1) :
    bernoulliMeasure (1 : ℝ) 0 q ∈ bernoulliClass :=
  ⟨q, hq, rfl⟩

private theorem isProbabilityMeasure_of_mem {P : Measure ℝ} (hP : P ∈ bernoulliClass) :
    IsProbabilityMeasure P := by
  obtain ⟨q, -, rfl⟩ := hP
  infer_instance

/- A bandit whose arms all have laws in the class is the Bernoulli bandit of its success
probabilities. -/
private theorem exists_eq_bernoulliBandit {ν : StochasticBandit k}
    (hν : ∀ i, ν.law i ∈ bernoulliClass) :
    ∃ p : Fin k → unitInterval, (∀ i, p i ∈ Set.Ioo 0 1) ∧ ν = bernoulliBandit p := by
  choose p hp hlaw using hν
  refine ⟨p, hp, ?_⟩
  obtain ⟨law, hlaw'⟩ := ν
  change (⟨law, hlaw'⟩ : StochasticBandit k) =
    ⟨fun i ↦ bernoulliMeasure (1 : ℝ) 0 (p i), fun _ ↦ inferInstance⟩
  congr 1
  funext i
  exact (hlaw i).symm

private theorem pos_maxProb [NeZero k] {p : Fin k → unitInterval}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) : 0 < maxProb p :=
  (hp 0).1.trans_le (le_maxProb p 0)

private theorem maxProb_lt_one [NeZero k] {p : Fin k → unitInterval}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) : maxProb p < 1 :=
  (sup'_lt_iff univ_nonempty).2 fun i _ ↦ (hp i).2

private theorem coe_maxProb_eq_of_not_lt [NeZero k] {p : Fin k → unitInterval} {i : Fin k}
    (hi : ¬p i < maxProb p) : (maxProb p : ℝ) = p i :=
  congrArg Subtype.val (le_antisymm (not_lt.1 hi) (le_maxProb p i))

/-- **Bernoulli $d_{\inf}$ is at most the binary relative entropy.** For $\mu \in [0, 1]$ and
$0 < \mu^* < 1$, the infimum of $\mathrm{KL}(\mathrm{Ber}(\mu), P')$ over the laws $P'$ on
$\mathbb{R}$ that put mass $q$ on $1$ and $1 - q$ on $0$, with $0 < q < 1$, and whose mean $q$ is
larger than $\mu^*$, is at most $d(\mu, \mu^*)$, the binary relative entropy, in $[0, \infty]$.
Here $\mathrm{Ber}(\mu)$ puts mass $\mu$ on $1$ and $1 - \mu$ on $0$.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 1,
equation (1), p. 360 (the infimum of the Kullback–Leibler divergences over the laws of the model
with a larger mean) and Section 3, Corollary 3, pp. 363–364 (its value $d(\mu_a, \mu_{a^*})$ for
Bernoulli rewards); the source does not state this inequality separately, which is proved
here. -/
theorem dInf_bernoulliClass_le {μ μstar : unitInterval} (h0 : 0 < μstar) (h1 : μstar < 1) :
    dInf (bernoulliMeasure (1 : ℝ) 0 μ) μstar bernoulliClass ≤ binaryRelativeEntropy μ μstar := by
  have hc : ContinuousAt (binaryRelativeEntropy μ) μstar :=
    (MathlibExt.InformationTheory.continuousAt_binaryRelativeEntropy h0.ne' h1.ne).comp
      (continuous_const.prodMk continuous_id).continuousAt
  set F : ℝ → ℝ≥0∞ := fun q ↦ binaryRelativeEntropy μ (Set.projIcc 0 1 zero_le_one q) with hF
  have hproj : Tendsto (Set.projIcc (0 : ℝ) 1 zero_le_one) (𝓝 (μstar : ℝ)) (𝓝 μstar) := by
    have h := (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto (μstar : ℝ)
    rwa [Set.projIcc_val] at h
  have hFc : Tendsto F (𝓝[>] (μstar : ℝ)) (𝓝 (binaryRelativeEntropy μ μstar)) :=
    (hc.tendsto.comp hproj).mono_left nhdsWithin_le_nhds
  have hs1 : (μstar : ℝ) < 1 := h1
  refine ge_of_tendsto hFc ?_
  filter_upwards [Ioo_mem_nhdsGT hs1] with q hq
  have hq0 : (0 : ℝ) ≤ q := μstar.2.1.trans hq.1.le
  set r : unitInterval := ⟨q, hq0, hq.2.le⟩ with hr
  have hrI : r ∈ Set.Ioo (0 : unitInterval) 1 :=
    ⟨show (0 : ℝ) < q from (show (0 : ℝ) < μstar from h0).trans hq.1, show q < 1 from hq.2⟩
  have hFq : F q = binaryRelativeEntropy μ r := by
    simp only [F]
    rw [Set.projIcc_of_mem _ ⟨hq0, hq.2.le⟩]
  rw [hFq]
  unfold dInf
  refine (iInf₂_le _ (mem_bernoulliClass hrI)).trans (iInf_le_of_le ?_ ?_)
  · rw [integral_bernoulliMeasure]
    simpa [r] using hq.1
  · exact (MathlibExt.InformationTheory.klDiv_bernoulliMeasure one_ne_zero μ r).le

/-- **Bernoulli $d_{\inf}$ is the binary relative entropy.** For $\mu, \mu^* \in [0, 1]$ with
$\mu \le \mu^*$ and $0 < \mu^* < 1$, the infimum of $\mathrm{KL}(\mathrm{Ber}(\mu), P')$ over the
laws $P'$ on $\mathbb{R}$ that put mass $q$ on $1$ and $1 - q$ on $0$, with $0 < q < 1$, and whose
mean $q$ is larger than $\mu^*$, is $d(\mu, \mu^*)$, the binary relative entropy, in
$[0, \infty]$. Here $\mathrm{Ber}(\mu)$ puts mass $\mu$ on $1$ and $1 - \mu$ on $0$.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 1,
equation (1), p. 360 (the infimum of the Kullback–Leibler divergences over the laws of the model
with a larger mean) and Section 3, Corollary 3, pp. 363–364 (its value $d(\mu_a, \mu_{a^*})$ for
Bernoulli rewards); the source does not state this identity separately, which is proved here. -/
theorem dInf_bernoulliClass {μ μstar : unitInterval} (hμ : μ ≤ μstar) (h0 : 0 < μstar)
    (h1 : μstar < 1) :
    dInf (bernoulliMeasure (1 : ℝ) 0 μ) μstar bernoulliClass = binaryRelativeEntropy μ μstar := by
  refine le_antisymm (dInf_bernoulliClass_le h0 h1) ?_
  unfold dInf
  refine le_iInf₂ fun P' hP' ↦ le_iInf fun hlt ↦ ?_
  obtain ⟨q, -, rfl⟩ := hP'
  have hq : μstar ≤ q := by
    rw [integral_bernoulliMeasure] at hlt
    have hlt' : (μstar : ℝ) < q := by simpa using hlt
    exact hlt'.le
  rw [MathlibExt.InformationTheory.klDiv_bernoulliMeasure one_ne_zero]
  exact MathlibExt.InformationTheory.binaryRelativeEntropy_monotoneOn_right μ hμ (hμ.trans hq) hq

/- The expected pull count in `[0, ∞]` is `ofReal` of the real one. -/
private theorem lintegral_pullCount_eq_ofReal {n : ℕ} (P : Measure (History k n))
    [IsFiniteMeasure P] (i : Fin k) :
    ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ h, (pullCount i h : ℝ) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_pullCount P i)
    (ae_of_all _ fun h ↦ Nat.cast_nonneg _)]
  simp_rw [ENNReal.ofReal_natCast]

/- From a lower bound `ofReal a ≤ liminf (ofReal x_n / ofReal (log n))` with `x_n ≥ 0`: for every
`c < a`, eventually `c log n ≤ x_n`. -/
private theorem eventually_mul_log_le_of_le_liminf {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {a c : ℝ}
    (hc : c < a)
    (h : ENNReal.ofReal a ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (x n) / ENNReal.ofReal (Real.log n)) atTop) :
    ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ x n := by
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    nlinarith [mul_nonneg (neg_nonneg.2 hc0) hL, hx n]
  · have hlt := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans hc)).2 hc) h
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_ge_atTop 2] with n hn hn2
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    rw [← ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_lt_ofReal_iff'] at hn
    exact ((lt_div_iff₀ hL).1 hn.1).le

/-- **Lai–Robbins lower bound for interior Bernoulli arms.** Let $\mathcal{B}$ be the set of the
laws on $\mathbb{R}$ that put mass $q$ on $1$ and $1 - q$ on $0$, with $0 < q < 1$, and let $\pi$
be a policy that is consistent over the $k$-armed bandits whose arms all have laws in
$\mathcal{B}$: its regret is $o(n^a)$ on each of them, for every $a > 0$. Let
$p_1, \dots, p_k \in (0, 1)$ be success probabilities, $\nu$ the bandit whose arm $i$ has law
$\mathrm{Ber}(p_i)$, $\mu^* = \max_i p_i$, and $d$ the binary relative entropy. For every
suboptimal arm $i$ ($p_i < \mu^*$),
$$\liminf_{n \to \infty} \frac{\mathbb{E}[T_i(n)]}{\log n} \ge \frac{1}{d(p_i, \mu^*)},$$
and
$$\liminf_{n \to \infty} \frac{R_n}{\log n} \ge \sum_{i : p_i < \mu^*}
\frac{\mu^* - p_i}{d(p_i, \mu^*)},$$
where $T_i(n)$ is the number of pulls of arm $i$ in the first $n$ rounds, $R_n$ the regret, and the
expectations are taken under the canonical bandit model. The lower limits are taken in
$[0, \infty]$.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 1,
equations (1) and (2), p. 360 (the lower bound of Lai and Robbins and of Burnetas and Katehakis,
stated there for any policy) and Section 3, Corollary 3, pp. 363–364 (its Bernoulli form, with
$d(\mu_a, \mu_{a^*})$, stated there for the pull counts with probability tending to one); the
source does not state these bounds on expectations for policies consistent over the interior
Bernoulli class, the hypothesis made here, which are proved here. -/
theorem le_liminf_div_log_of_isConsistent [NeZero k] {π : Policy k}
    (hπ : IsConsistent (fun _ ↦ bernoulliClass) π) {p : Fin k → unitInterval}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    (∀ i, p i < maxProb p →
      (binaryRelativeEntropy (p i) (maxProb p))⁻¹ ≤
        liminf (fun n : ℕ ↦ (∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw (bernoulliBandit p) π n) /
          ENNReal.ofReal (Real.log n)) atTop) ∧
    ∑ i ∈ univ.filter (fun i ↦ p i < maxProb p),
        ENNReal.ofReal ((maxProb p : ℝ) - p i) / binaryRelativeEntropy (p i) (maxProb p) ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (regret (bernoulliBandit p) π n) /
        ENNReal.ofReal (Real.log n)) atTop := by
  have hℳ : ∀ i, ∀ P ∈ (fun _ : Fin k ↦ bernoulliClass) i, IsProbabilityMeasure P :=
    fun _ _ hP ↦ isProbabilityMeasure_of_mem hP
  have hℰ : ∀ ν : StochasticBandit k, (∀ i, ν.law i ∈ (fun _ : Fin k ↦ bernoulliClass) i) →
      ν.HasFiniteMeans := by
    intro ν hν
    obtain ⟨q, -, rfl⟩ := exists_eq_bernoulliBandit hν
    exact hasFiniteMeans_bernoulliBandit q
  have hν : ∀ i, (bernoulliBandit p).law i ∈ (fun _ : Fin k ↦ bernoulliClass) i :=
    fun i ↦ mem_bernoulliClass (hp i)
  obtain ⟨hT, hR, -⟩ := Bandit.IsConsistent.le_liminf_div_log hℳ hℰ hπ hν
  have h0 := pos_maxProb hp
  have h1 := maxProb_lt_one hp
  have hlt : ∀ i, (bernoulliBandit p).mean i < (bernoulliBandit p).maxMean ↔ p i < maxProb p :=
    fun i ↦ by
      rw [mean_bernoulliBandit, maxMean_bernoulliBandit]
      exact Subtype.coe_lt_coe
  have hdinf : ∀ i, (⨅ P' ∈ bernoulliClass, ⨅ (_ : (bernoulliBandit p).maxMean < ∫ x, x ∂P'),
      klDiv ((bernoulliBandit p).law i) P') ≤ binaryRelativeEntropy (p i) (maxProb p) :=
    fun i ↦ by
      rw [maxMean_bernoulliBandit, law_bernoulliBandit]
      exact dInf_bernoulliClass_le h0 h1
  refine ⟨fun i hi ↦ (ENNReal.inv_le_inv.2 (hdinf i)).trans (hT i ((hlt i).2 hi)), ?_⟩
  refine le_trans ?_ hR
  rw [show univ.filter (fun i ↦ (bernoulliBandit p).mean i < (bernoulliBandit p).maxMean) =
      univ.filter (fun i ↦ p i < maxProb p) from filter_congr fun i _ ↦ hlt i]
  refine sum_le_sum fun i _ ↦ ?_
  have hnum : ENNReal.ofReal ((maxProb p : ℝ) - p i) =
      ENNReal.ofReal ((bernoulliBandit p).maxMean - (bernoulliBandit p).mean i) := by
    rw [maxMean_bernoulliBandit, mean_bernoulliBandit]
  rw [hnum]
  exact ENNReal.div_le_div_left (hdinf i) _

/-- **Lai–Robbins lower bound for interior Bernoulli arms, eventual form.** Let $\pi$ be a policy
that is consistent over the $k$-armed bandits whose arms all have laws on $\mathbb{R}$ putting
mass $q$ on $1$ and $1 - q$ on $0$ with $0 < q < 1$. Let $p_1, \dots, p_k \in (0, 1)$, let $\nu$
be the bandit whose arm $i$ has this law with $q = p_i$, let $\mu^* = \max_i p_i$, and let $d$ be
the binary relative entropy. For every suboptimal arm $i$ ($p_i < \mu^*$) and every real
$c < 1/d(p_i, \mu^*)$, eventually $c \log n \le \mathbb{E}[T_i(n)]$; and for every real
$c < \sum_{i : p_i < \mu^*} (\mu^* - p_i)/d(p_i, \mu^*)$, eventually $c \log n \le R_n$. Here
$T_i(n)$ is the number of pulls of arm $i$ in the first $n$ rounds, $R_n$ the regret, and the
expectations are taken under the canonical bandit model; $d(p_i, \mu^*)$ is finite and positive.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 1,
equations (1) and (2), p. 360 (the lower bound of Lai and Robbins and of Burnetas and Katehakis,
stated there for any policy) and Section 3, Corollary 3, pp. 363–364 (its Bernoulli form); the
source does not state these eventual bounds on expectations for policies consistent over the
interior Bernoulli class, the hypothesis made here, which are proved here. -/
theorem eventually_le_of_isConsistent [NeZero k] {π : Policy k}
    (hπ : IsConsistent (fun _ ↦ bernoulliClass) π) {p : Fin k → unitInterval}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    (∀ i, p i < maxProb p → ∀ c : ℝ, c < (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ →
      ∀ᶠ n : ℕ in atTop,
        c * Real.log n ≤ ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) ∧
    ∀ c : ℝ, c < ∑ i ∈ univ.filter (fun i ↦ p i < maxProb p),
        ((maxProb p : ℝ) - p i) / (binaryRelativeEntropy (p i) (maxProb p)).toReal →
      ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ regret (bernoulliBandit p) π n := by
  obtain ⟨hT, hR⟩ := le_liminf_div_log_of_isConsistent hπ hp
  have h1 := maxProb_lt_one hp
  have hfin : ∀ i, binaryRelativeEntropy (p i) (maxProb p) ≠ ⊤ := fun i ↦
    (MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff _ _).not.2
      (by simp [(pos_maxProb hp).ne', h1.ne])
  have hd : ∀ i, p i < maxProb p →
      binaryRelativeEntropy (p i) (maxProb p) =
        ENNReal.ofReal (binaryRelativeEntropy (p i) (maxProb p)).toReal :=
    fun i _ ↦ (ENNReal.ofReal_toReal (hfin i)).symm
  refine ⟨fun i hi c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hpos := MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_pos hi.ne
      (pos_maxProb hp).ne' h1.ne
    refine eventually_mul_log_le_of_le_liminf (fun n ↦ integral_nonneg fun h ↦ Nat.cast_nonneg _)
      hc ?_
    have h := hT i hi
    rw [hd i hi, ← ENNReal.ofReal_inv_of_pos hpos] at h
    simpa only [lintegral_pullCount_eq_ofReal] using h
  · refine eventually_mul_log_le_of_le_liminf
      (fun n ↦ regret_nonneg _ _ (hasFiniteMeans_bernoulliBandit p) n) hc (le_trans ?_ hR)
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ div_nonneg
      (sub_nonneg.2 (Subtype.coe_le_coe.2 (le_maxProb p i))) ENNReal.toReal_nonneg]
    refine le_of_eq (sum_congr rfl fun i hi ↦ ?_)
    have hi' := (mem_filter.1 hi).2
    rw [ENNReal.ofReal_div_of_pos (MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_pos
        hi'.ne (pos_maxProb hp).ne' h1.ne),
      ENNReal.ofReal_toReal (hfin i)]

/-- **Consistency over the interior Bernoulli class from logarithmic pull counts.** Let $\pi$ be
a policy for $k$ arms. Suppose that for all success probabilities $p_1, \dots, p_k \in (0, 1)$
(ties among the largest ones allowed) and every arm $i$ with $p_i < \max_j p_j$, there is a real
$C$ such that eventually $\mathbb{E}[T_i(n)] \le C \log n$, where $T_i(n)$ is the number of pulls
of arm $i$ in the first $n$ rounds on the bandit whose arm $j$ puts mass $p_j$ on $1$ and
$1 - p_j$ on $0$, under the canonical bandit model. Then $\pi$ is consistent over the class of
these bandits: on each of them its regret is $o(n^a)$ for every $a > 0$.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 3,
Theorems 1 and 2, p. 363 (logarithmic bounds on the regret and on the pull counts of KL-UCB);
the source does not state this implication, which is proved here. -/
theorem isConsistent_of_eventually_le [NeZero k] {π : Policy k}
    (h : ∀ p : Fin k → unitInterval, (∀ i, p i ∈ Set.Ioo 0 1) → ∀ i, p i < maxProb p →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n ≤ C * Real.log n) :
    IsConsistent (fun _ ↦ bernoulliClass) π := by
  intro ν hν r hr
  obtain ⟨p, hp, rfl⟩ := exists_eq_bernoulliBandit hν
  have hC : ∀ i, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((maxProb p : ℝ) - p i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n ≤
        C * Real.log n := by
    intro i
    by_cases hi : p i < maxProb p
    · obtain ⟨C, hC⟩ := h p hp i hi
      refine ⟨((maxProb p : ℝ) - p i) * max C 0, ?_⟩
      filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
      have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hΔ : 0 ≤ (maxProb p : ℝ) - p i := sub_nonneg.2 (Subtype.coe_le_coe.2 (le_maxProb p i))
      calc ((maxProb p : ℝ) - p i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n
          ≤ ((maxProb p : ℝ) - p i) * (max C 0 * Real.log n) :=
            mul_le_mul_of_nonneg_left (hn.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)) hΔ
        _ = ((maxProb p : ℝ) - p i) * max C 0 * Real.log n := by ring
    · refine ⟨0, Eventually.of_forall fun n ↦ ?_⟩
      simp [coe_maxProb_eq_of_not_lt hi]
  choose C hCev using hC
  have hO : (fun n : ℕ ↦ regret (bernoulliBandit p) π n) =O[atTop] fun n : ℕ ↦ Real.log n := by
    refine IsBigO.of_bound (∑ i, C i) ?_
    filter_upwards [eventually_all.2 hCev, eventually_ge_atTop 1] with n hn hn1
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    rw [Real.norm_of_nonneg (regret_nonneg _ _ (hasFiniteMeans_bernoulliBandit p) n),
      Real.norm_of_nonneg hL,
      regret_eq_sum_sub_mul_integral_pullCount _ _ (hasFiniteMeans_bernoulliBandit p) n, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [maxMean_bernoulliBandit, mean_bernoulliBandit]
    exact hn i
  exact hO.trans_isLittleO
    ((isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop)

/-- **Asymptotic optimality on the interior Bernoulli class from sharp pull-count bounds.** Let
$\pi$ be a policy for $k$ arms and $d$ the binary relative entropy. Suppose that for all success
probabilities $p_1, \dots, p_k \in (0, 1)$ (ties among the largest ones allowed), with
$\mu^* = \max_j p_j$, every arm $i$ with $p_i < \mu^*$ and every real $c > 1/d(p_i, \mu^*)$,
eventually $\mathbb{E}[T_i(n)] \le c \log n$, where $T_i(n)$ is the number of pulls of arm $i$ in
the first $n$ rounds on the bandit whose arm $j$ puts mass $p_j$ on $1$ and $1 - p_j$ on $0$,
under the canonical bandit model. Then $\pi$ is consistent over the class of these bandits, and
on each of them, for every suboptimal arm $i$,
$$\lim_{n \to \infty} \frac{\mathbb{E}[T_i(n)]}{\log n} = \frac{1}{d(p_i, \mu^*)}
\quad\text{and}\quad
\lim_{n \to \infty} \frac{R_n}{\log n} = \sum_{i : p_i < \mu^*} \frac{\mu^* - p_i}{d(p_i, \mu^*)},$$
where $R_n$ is the regret.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 3,
Theorem 2, p. 363 (the bound
$\limsup_{n \to \infty} \mathbb{E}[N_n(a)]/\log n \le 1/d(\mu_a, \mu_{a^*})$ for KL-UCB) and
Corollary 3, pp. 363–364 (asymptotic optimality of KL-UCB for Bernoulli rewards); the source
draws this conclusion for KL-UCB only, and the statement for a policy satisfying such bounds is
proved here. -/
theorem tendsto_div_log_of_eventually_le [NeZero k] {π : Policy k}
    (h : ∀ p : Fin k → unitInterval, (∀ i, p i ∈ Set.Ioo 0 1) → ∀ i, p i < maxProb p →
      ∀ c : ℝ, (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ < c →
        ∀ᶠ n : ℕ in atTop,
          ∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n ≤ c * Real.log n)
    {p : Fin k → unitInterval} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    IsConsistent (fun _ ↦ bernoulliClass) π ∧
    (∀ i, p i < maxProb p →
      Tendsto (fun n : ℕ ↦
          (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) / Real.log n) atTop
        (𝓝 (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹)) ∧
    Tendsto (fun n : ℕ ↦ regret (bernoulliBandit p) π n / Real.log n) atTop
      (𝓝 (∑ i ∈ univ.filter (fun i ↦ p i < maxProb p),
        ((maxProb p : ℝ) - p i) / (binaryRelativeEntropy (p i) (maxProb p)).toReal)) := by
  have hcons : IsConsistent (fun _ ↦ bernoulliClass) π :=
    isConsistent_of_eventually_le fun q hq i hi ↦ ⟨_, h q hq i hi _ (lt_add_one _)⟩
  have hlow := (eventually_le_of_isConsistent hcons hp).1
  have hT : ∀ i, p i < maxProb p →
      Tendsto (fun n : ℕ ↦
          (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) / Real.log n) atTop
        (𝓝 (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹) := by
    intro i hi
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨c, hbc, hca⟩ := exists_between hb
      filter_upwards [hlow i hi c hca, eventually_ge_atTop 2] with n hn hn2
      have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      exact hbc.trans_le ((le_div_iff₀ hL).2 hn)
    · obtain ⟨c, hac, hcb⟩ := exists_between hb
      filter_upwards [h p hp i hi c hac, eventually_ge_atTop 2] with n hn hn2
      have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      exact ((div_le_iff₀ hL).2 hn).trans_lt hcb
  refine ⟨hcons, hT, ?_⟩
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i, ((maxProb p : ℝ) - p i) *
      ((∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) / Real.log n)) atTop
      (𝓝 (∑ i, if p i < maxProb p then ((maxProb p : ℝ) - p i) *
        (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ else 0)) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    by_cases hi : p i < maxProb p
    · simp only [hi, ite_true]
      exact (hT i hi).const_mul _
    · simp only [hi, ite_false, coe_maxProb_eq_of_not_lt hi, sub_self, zero_mul]
      exact tendsto_const_nhds
  rw [← sum_filter] at hsum
  have hF : (fun n : ℕ ↦ regret (bernoulliBandit p) π n / Real.log n) =
      fun n : ℕ ↦ ∑ i, ((maxProb p : ℝ) - p i) *
        ((∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) / Real.log n) := by
    funext n
    rw [regret_eq_sum_sub_mul_integral_pullCount _ _ (hasFiniteMeans_bernoulliBandit p) n,
      sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [maxMean_bernoulliBandit, mean_bernoulliBandit, mul_div_assoc]
  rw [hF]
  simpa only [div_eq_mul_inv] using hsum

end Cslib.MachineLearning.KLUCB
