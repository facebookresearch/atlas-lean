/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLUCB.Basic
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Distributions.BinomialTypeBound
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# Tail sums on Bernoulli reward stacks

On the reward stacks of a Bernoulli bandit, the first $s$ entries of an arm's stack are
independent trials with the arm's success probability, so the number of successes among them has
the binomial law (`measureReal_stackHits_eq`), and the expectation of any function of it is a
finite sum (`integral_comp_stackHits`).

Two sums over the stack length $s$ are bounded uniformly in the horizon. Below the success
probability $p_i$ of an arm, at a level $\theta < p_i$, the expectations of
$\exp(s \, d(\hat p_s, \theta))$ on the event $\hat p_s \le \theta$ have bounded partial sums
(`exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le`), where $\hat p_s$ is the
proportion of successes among the first $s$ entries (`stackRate`) and $d$ the binary relative
entropy. Above it, at a level $\eta > p_i$, the probabilities of $\eta < \hat p_s$ have bounded
partial sums (`exists_sum_measureReal_lt_stackRate_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory (binaryRelativeEntropy)
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-! ### The number of successes -/

/- The number of successes among the first `s` entries of arm `i`'s stack, as the number of
positions `j < s` at which the entry is `1`. -/
private theorem stackHits_eq_ncard (i : Fin k) (s : ℕ) (x : ℕ → Fin k → ℝ) :
    stackHits i s x = {j : Fin s | x j i = 1}.ncard := by
  rw [stackHits, card_filter, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter,
    sum_range (fun j ↦ if x j i = 1 then 1 else 0)]

/-- **Number of successes on a Bernoulli stack.** Let $p_0, \dots, p_{k-1} \in [0, 1]$ and draw the
reward stacks of the Bernoulli bandit with these success probabilities (`bernoulliBandit`) from
the product of the reward laws (`UCB.stackLaw`): every entry $X_{j,i}$ of arm $i$'s stack equals
$1$ with probability $p_i$ and $0$ otherwise, all independent. For an arm $i$ and
$s, m \in \mathbb{N}$, the probability that exactly $m$ of the entries $X_{1,i}, \dots, X_{s,i}$
equal $1$ is the binomial mass
$$\binom{s}{m} p_i^m (1 - p_i)^{s - m},$$
where $\binom{s}{m} = 0$ for $m > s$ and the exponent $s - m$ is truncated at $0$.

In Lean, positions are counted from $0$ and the number of successes is `stackHits i s`.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Corollary 3, pp. 363–364.
The source supplies the independent arm sequences and Bernoulli specialization. The
binomial formula here is for a fixed number of observations from one such sequence.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem measureReal_stackHits_eq (p : Fin k → unitInterval) (i : Fin k) (s m : ℕ) :
    (UCB.stackLaw (bernoulliBandit p)).real {x | stackHits i s x = m} =
      (s.choose m : ℝ) * (p i : ℝ) ^ m * (1 - (p i : ℝ)) ^ (s - m) := by
  have hentry : ∀ j : ℕ, Measurable fun x : ℕ → Fin k → ℝ ↦ x j i :=
    fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hE : ∀ j : Fin s, MeasurableSet {x : ℕ → Fin k → ℝ | x j i = 1} :=
    fun j ↦ hentry j (measurableSet_singleton 1)
  have hind : iIndepFun (fun (j : Fin s) (x : ℕ → Fin k → ℝ) ↦ x j i)
      (UCB.stackLaw (bernoulliBandit p)) :=
    (iIndepFun_stack (bernoulliBandit p)).precomp (g := fun j : Fin s ↦ ((j : ℕ), i))
      fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1
  have hset : iIndepSet (fun j : Fin s ↦ {x : ℕ → Fin k → ℝ | x j i = 1})
      (UCB.stackLaw (bernoulliBandit p)) :=
    (iIndepSet_iff_meas_biInter hE).mpr fun t ↦
      hind.measure_inter_preimage_eq_mul t (sets := fun _ ↦ {1})
        fun _ _ ↦ measurableSet_singleton 1
  have hp : ∀ j : Fin s,
      (UCB.stackLaw (bernoulliBandit p)).real {x : ℕ → Fin k → ℝ | x j i = 1} = p i := by
    intro j
    have h := map_measureReal_apply (μ := UCB.stackLaw (bernoulliBandit p)) (hentry j)
      (measurableSet_singleton (1 : ℝ))
    rw [show (UCB.stackLaw (bernoulliBandit p)).map (fun x : ℕ → Fin k → ℝ ↦ x j i) =
        bernoulliMeasure (1 : ℝ) 0 (p i) from map_stack_apply (bernoulliBandit p) j i,
      bernoulliMeasure_real_apply_of_mem_of_notMem (p i) (measurableSet_singleton 1)
        (Set.mem_singleton 1) (by simp)] at h
    exact h.symm
  rw [← hset.measureReal_ncard_eq hE hp m]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, stackHits_eq_ncard]

/- A function of the number of successes is the sum, over its possible values, of the indicators
of the events that it takes them. -/
private theorem comp_stackHits_eq_sum (i : Fin k) (s : ℕ) (g : ℕ → ℝ) :
    (fun x ↦ g (stackHits i s x)) = fun x ↦ ∑ m ∈ range (s + 1),
      {y : ℕ → Fin k → ℝ | stackHits i s y = m}.indicator (fun _ ↦ g m) x := by
  funext x
  rw [sum_eq_single (stackHits i s x)]
  · exact (Set.indicator_of_mem
      (show x ∈ {y : ℕ → Fin k → ℝ | stackHits i s y = stackHits i s x} from rfl)
      (fun _ ↦ g (stackHits i s x))).symm
  · intro b _ hb
    refine Set.indicator_of_notMem (fun h ↦ hb ?_) _
    rw [Set.mem_ofPred_eq] at h
    exact h.symm
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (stackHits_le i s x))) h

/- Every function of the number of successes is integrable under the law of the stacks. -/
private theorem integrable_comp_stackHits (p : Fin k → unitInterval) (i : Fin k) (s : ℕ)
    (g : ℕ → ℝ) :
    Integrable (fun x ↦ g (stackHits i s x)) (UCB.stackLaw (bernoulliBandit p)) := by
  rw [comp_stackHits_eq_sum]
  exact integrable_finsetSum _ fun m _ ↦
    (integrable_const (g m)).indicator (measurable_stackHits i s (measurableSet_singleton m))

/-- **Expectation of a function of the number of successes.** Let $p_0, \dots, p_{k-1} \in [0, 1]$
and draw the reward stacks of the Bernoulli bandit with these success probabilities from the
product of the reward laws (`UCB.stackLaw`). For an arm $i$, $s \in \mathbb{N}$ and any function
$g : \mathbb{N} \to \mathbb{R}$, with $S_s$ the number of the entries $X_{1,i}, \dots, X_{s,i}$
equal to $1$,
$$\mathbb{E}[g(S_s)] = \sum_{m=0}^{s} g(m) \binom{s}{m} p_i^m (1 - p_i)^{s - m}.$$

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and Corollary 3, pp. 363–364.
The source specifies the arm sequences. This expectation formula concerns any function
of the success count in a fixed Bernoulli prefix; it is not stated in the source.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem integral_comp_stackHits (p : Fin k → unitInterval) (i : Fin k) (s : ℕ) (g : ℕ → ℝ) :
    ∫ x, g (stackHits i s x) ∂UCB.stackLaw (bernoulliBandit p) =
      ∑ m ∈ range (s + 1),
        g m * ((s.choose m : ℝ) * (p i : ℝ) ^ m * (1 - (p i : ℝ)) ^ (s - m)) := by
  have hmeas : ∀ m, MeasurableSet {x : ℕ → Fin k → ℝ | stackHits i s x = m} :=
    fun m ↦ measurable_stackHits i s (measurableSet_singleton m)
  rw [comp_stackHits_eq_sum, integral_finsetSum _ fun m _ ↦
    (integrable_const (g m)).indicator (hmeas m)]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator_const _ (hmeas m), smul_eq_mul, measureReal_stackHits_eq]
  exact mul_comm _ _

/-! ### Summing over the stack length -/

/- Partial sums over `s ≥ 1` of terms bounded by `(s + 1) e^{-c s}`, `c > 0`, are bounded. -/
private theorem exists_sum_Icc_le {F : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : ∀ s, 1 ≤ s → F s ≤ ((s : ℝ) + 1) * Real.exp (-c) ^ s) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Icc 1 n, F s ≤ C := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hsum : Summable fun s : ℕ ↦ ((s : ℝ) + 1) * Real.exp (-c) ^ s := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-c))
      (by rwa [Real.norm_of_nonneg hr0])
    have h2 := summable_geometric_of_lt_one hr0 hr1
    convert h1.add h2 using 1
    funext s
    ring
  refine ⟨∑' s : ℕ, ((s : ℝ) + 1) * Real.exp (-c) ^ s, fun n ↦ ?_⟩
  calc ∑ s ∈ Icc 1 n, F s ≤ ∑ s ∈ Icc 1 n, ((s : ℝ) + 1) * Real.exp (-c) ^ s :=
        sum_le_sum fun s hs ↦ hF s (mem_Icc.mp hs).1
    _ ≤ ∑' s : ℕ, ((s : ℝ) + 1) * Real.exp (-c) ^ s :=
        hsum.sum_le_tsum _ fun s _ ↦ mul_nonneg (by positivity) (pow_nonneg hr0 s)

/-! ### Below the success probability -/

/-- **Weighted lower deviation of a Bernoulli stack is integrable.** Let $p_0, \dots, p_{k-1} \in
[0, 1]$, draw the reward stacks of the Bernoulli bandit with these success probabilities from the
product of the reward laws (`UCB.stackLaw`), let $i$ be an arm, $\theta \in [0, 1]$ and
$s \in \mathbb{N}$, let $\hat p_s = \min(1, S_s / s)$ (`stackRate`), where $S_s$ is the number of
the entries $X_{1,i}, \dots, X_{s,i}$ equal to $1$ and $S_s / 0 = 0$, and let $d$ be the binary
relative entropy in nats (`binaryRelativeEntropy`). The function equal to
$e^{s\, d(\hat p_s, \theta)}$ where $\hat p_s \le \theta$ and to $0$ elsewhere is integrable.

In Lean, $d$ is valued in $[0, \infty]$ and enters through `ENNReal.toReal`, which maps
$\infty$ to $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
§2, p. 362, and §6, proof of Theorem 2, pp. 370–372.
The divergence is the source’s Bernoulli divergence. This integrability statement for
a fixed, weighted prefix is specific to the bound proved here.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem integrable_exp_binaryRelativeEntropy_stackRate (p : Fin k → unitInterval) (i : Fin k)
    (θ : unitInterval) (s : ℕ) :
    Integrable (fun x ↦ if stackRate i s x ≤ θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate i s x) θ).toReal) else 0)
      (UCB.stackLaw (bernoulliBandit p)) :=
  integrable_comp_stackHits p i s fun m ↦ if ofCounts m s ≤ θ then
    Real.exp (s * (binaryRelativeEntropy (ofCounts m s) θ).toReal) else 0

/-- **Weighted lower deviation of a Bernoulli stack.** Let $p_0, \dots, p_{k-1} \in [0,1]$.
Draw the reward stacks of the Bernoulli bandit with these success probabilities from the product of
its reward laws. Let $i$ be an arm with $p_i \ne 1$ and let $\theta \in [0,1]$ with
$\theta < p_i$. For $s \ge 1$ let $\hat p_s = S_s / s$ (`stackRate`), where $S_s$ is the number of
the entries $X_{1,i}, \dots, X_{s,i}$ equal to $1$, and let $d$ be the binary relative entropy in
nats (`binaryRelativeEntropy`). Then
$$\mathbb{E}\bigl[\mathbf{1}\{\hat p_s \le \theta\}\, e^{s\, d(\hat p_s, \theta)}\bigr] \le
  (s + 1)\, e^{-s\, d(\theta, p_i)}.$$

In Lean, $d$ is valued in $[0, \infty]$ and enters through `ENNReal.toReal`, which maps
$\infty$ to $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf. Here $s$, $\hat p_s$ and $d$
play the roles of the number of draws, the empirical mean and the Bernoulli divergence in the
upper-confidence bound of KL-UCB (§2, p. 362) for an optimal arm. In the proof of Theorem 2
(§6, p. 371) the source bounds the expected number of rounds at which that bound falls below the
optimal mean through its Theorem 10 (Appendix A, p. 374) instead; it does not state the bound
above. -/
theorem integral_exp_binaryRelativeEntropy_stackRate_le {p : Fin k → unitInterval} {i : Fin k}
    {θ : unitInterval} (hθp : θ < p i) (hp1 : p i ≠ 1) {s : ℕ} (hs : 1 ≤ s) :
    ∫ x, (if stackRate i s x ≤ θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate i s x) θ).toReal) else 0)
      ∂UCB.stackLaw (bernoulliBandit p) ≤
      ((s : ℝ) + 1) * Real.exp (-(binaryRelativeEntropy θ (p i)).toReal) ^ s := by
  have hp0 : (0 : ℝ) < p i := lt_of_le_of_lt θ.2.1 (Subtype.coe_lt_coe.mpr hθp)
  have hp1' : (p i : ℝ) < 1 := lt_of_le_of_ne (p i).2.2 fun h ↦ hp1 (Subtype.ext h)
  have hint := integral_comp_stackHits p i s fun m ↦ if ofCounts m s ≤ θ then
    Real.exp (s * (binaryRelativeEntropy (ofCounts m s) θ).toReal) else 0
  refine (le_of_eq hint).trans ?_
  calc _ ≤ ∑ m ∈ range (s + 1), Real.exp (-(binaryRelativeEntropy θ (p i)).toReal) ^ s := by
        refine sum_le_sum fun m hm ↦ ?_
        have hm' : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
        split_ifs with h
        · have h1 := choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hs hm' (p i) hp0 hp1'
            (ofCounts m s) (coe_ofCounts hm')
          have h2 := MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_le_sub h hθp.le hp1
          refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) s)
          nlinarith
        · rw [zero_mul]
          positivity
    _ = ((s : ℝ) + 1) * Real.exp (-(binaryRelativeEntropy θ (p i)).toReal) ^ s := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Weighted lower deviations of a Bernoulli stack have bounded sums.** Let
$p_0, \dots, p_{k-1} \in [0, 1]$, draw the reward stacks of the Bernoulli bandit with these success
probabilities from the product of the reward laws (`UCB.stackLaw`), let $i$ be an arm with
$p_i \ne 1$ and let $\theta \in [0, 1]$ with $\theta < p_i$. For $s \ge 1$ let $\hat p_s = S_s / s$
(`stackRate`), where $S_s$ is the number of the entries $X_{1,i}, \dots, X_{s,i}$ equal to $1$,
and let $d$ be the binary relative entropy in nats (`binaryRelativeEntropy`). There is a real
number $C$ such that
$$\sum_{s=1}^{n} \mathbb{E}\bigl[\mathbf{1}\{\hat p_s \le \theta\}\,
  e^{s\, d(\hat p_s, \theta)}\bigr] \le C$$
for every $n \in \mathbb{N}$.

In Lean, $d$ is valued in $[0, \infty]$ and enters through `ENNReal.toReal`, which maps
$\infty$ to $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf. Here $s$, $\hat p_s$ and $d$
play the roles of the number of draws, the empirical mean and the Bernoulli divergence in the
upper-confidence bound of KL-UCB (§2, p. 362) for an optimal arm. In the proof of Theorem 2
(§6, p. 371) the source bounds the expected number of rounds at which that bound falls below the
optimal mean through its Theorem 10 (Appendix A, p. 374) instead; it does not state the bound
above, and the constant $C$ is not one of the source's. -/
theorem exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le {p : Fin k → unitInterval}
    {i : Fin k} {θ : unitInterval} (hθp : θ < p i) (hp1 : p i ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Icc 1 n, ∫ x, (if stackRate i s x ≤ θ then
        Real.exp (s * (binaryRelativeEntropy (stackRate i s x) θ).toReal) else 0)
      ∂UCB.stackLaw (bernoulliBandit p) ≤ C := by
  have hp0 : (0 : ℝ) < p i := lt_of_le_of_lt θ.2.1 (Subtype.coe_lt_coe.mpr hθp)
  have hp0' : p i ≠ 0 := fun h ↦ by simp [h] at hp0
  exact exists_sum_Icc_le
    (MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_pos (ne_of_lt hθp) hp0' hp1)
    fun s hs ↦ integral_exp_binaryRelativeEntropy_stackRate_le hθp hp1 hs

/-! ### Above the success probability -/

/-- **Bernoulli rewards are sub-Gaussian.** Let $p_0, \dots, p_{k-1} \in [0, 1]$. For every arm $i$
of the Bernoulli bandit with these success probabilities, the centred reward $r \mapsto r - p_i$
has a sub-Gaussian moment-generating function with parameter $1/4$ under the reward law of
arm $i$: $\mathbb{E}[e^{t (r - p_i)}] \le e^{t^2/8}$ for every real $t$.

In Lean the centring is at the mean (`StochasticBandit.mean`) of arm $i$, which is $p_i$
(`mean_bernoulliBandit`), and the parameter of `HasSubgaussianMGF` is the square of the scale:
$1/4 = \sigma^2$ for $\sigma = 1/2$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press
(2020), https://doi.org/10.1017/9781108571401, read in the authors' online edition
https://tor-lattimore.com/downloads/book/book.pdf, whose page numbers differ from the print
edition's; Example 5.6(c), p. 79: a random variable with mean zero and values in $[a, b]$ is
$(b - a)/2$-subgaussian in the sense of Definition 5.2, p. 77. -/
theorem hasSubgaussianMGF_bernoulliBandit (p : Fin k → unitInterval) (i : Fin k) :
    HasSubgaussianMGF (fun r ↦ r - (bernoulliBandit p).mean i) (1 / 4)
      ((bernoulliBandit p).law i) := by
  have hb : ∀ᵐ r ∂(bernoulliBandit p).law i, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [law_bernoulliBandit, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp)
      (by simp)
  have h := hasSubgaussianMGF_of_mem_Icc (μ := (bernoulliBandit p).law i) (X := id) (a := 0)
    (b := 1) measurable_id.aemeasurable hb
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := NNReal.eq (by push_cast; norm_num)
  rw [hc] at h
  exact h

/-- **Upper deviation of a Bernoulli stack.** Let $p_0, \dots, p_{k-1} \in [0, 1]$, draw the reward
stacks of the Bernoulli bandit with these success probabilities from the product of the reward
laws (`UCB.stackLaw`), let $i$ be an arm and $\eta \in [0, 1]$ with $p_i < \eta$. For
$s \ge 1$, with $\hat p_s = S_s / s$ (`stackRate`), where $S_s$ is the number of the entries
$X_{1,i}, \dots, X_{s,i}$ equal to $1$,
$$\mathbb{P}(\eta < \hat p_s) \le e^{-2 s (\eta - p_i)^2}.$$

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press
(2020), https://doi.org/10.1017/9781108571401, read in the authors' online edition
https://tor-lattimore.com/downloads/book/book.pdf, whose page numbers differ from the print
edition's; Hoeffding's inequality (5.8) in Note 4 of §5.4, p. 80, stated for sums of
independent random variables with values in bounded intervals; the bound above is its case of the
Bernoulli entries $X_{1,i}, \dots, X_{s,i}$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf. In the proof of Lemma 8 (§6,
p. 372) the source bounds the probability that the empirical mean of $s$ rewards of a suboptimal
arm exceeds a level $r$ by $e^{-s\, d(r, \mu_a)}$, with $d$ the Bernoulli divergence and
$\mu_a$ the arm's mean, instead of the bound above. -/
theorem measureReal_lt_stackRate_le (p : Fin k → unitInterval) (i : Fin k) {η : unitInterval}
    (hη : p i < η) {s : ℕ} (hs : 1 ≤ s) :
    (UCB.stackLaw (bernoulliBandit p)).real {x | η < stackRate i s x} ≤
      Real.exp (-(2 * ((η : ℝ) - p i) ^ 2)) ^ s := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := hsR.ne'
  have he0 : 0 < (η : ℝ) - (bernoulliBandit p).mean i := by
    rw [mean_bernoulliBandit]
    exact sub_pos.mpr (Subtype.coe_lt_coe.mpr hη)
  have hae : {x : ℕ → Fin k → ℝ | η < stackRate i s x} ≤ᵐ[UCB.stackLaw (bernoulliBandit p)]
      {x | (bernoulliBandit p).mean i + ((η : ℝ) - (bernoulliBandit p).mean i) ≤
        UCB.empMean (fun m ↦ x m i) s} := by
    filter_upwards [ae_binary_stack p] with x hx hlt
    have h1 := coe_stackRate_eq_empMean i s x (fun m _ ↦ hx m i)
    have h2 : (η : ℝ) < stackRate i s x := Subtype.coe_lt_coe.mpr hlt
    change (bernoulliBandit p).mean i + ((η : ℝ) - (bernoulliBandit p).mean i) ≤
      UCB.empMean (fun m ↦ x m i) s
    rw [← h1]
    linarith
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (UCB.iIndepFun_entry_sub (bernoulliBandit p) i ((bernoulliBandit p).mean i)) (n := s)
    (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub (hasSubgaussianMGF_bernoulliBandit p) m i)
    (ε := s * ((η : ℝ) - (bernoulliBandit p).mean i)) (mul_nonneg hsR.le he0.le)
  rw [← UCB.setOf_le_empMean_eq i _ _ hs] at h
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)).trans
    (h.trans_eq ?_)
  rw [← Real.exp_nat_mul, mean_bernoulliBandit]
  congr 1
  push_cast
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs0) (by norm_num))]
  ring

/-- **Upper deviations of a Bernoulli stack have bounded sums.** Let $p_0, \dots, p_{k-1}\in[0,1]$.
Draw the reward stacks of the Bernoulli bandit with these success probabilities from the product
of the reward laws (`UCB.stackLaw`), let $i$ be an arm and $\eta \in [0, 1]$ with $p_i < \eta$.
With $\hat p_s = S_s / s$ (`stackRate`), where $S_s$ is the number of the entries
$X_{1,i}, \dots, X_{s,i}$ equal to $1$, there is a real number $C$ such that
$$\sum_{s=1}^{n} \mathbb{P}(\eta < \hat p_s) \le C$$
for every $n \in \mathbb{N}$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press
(2020), https://doi.org/10.1017/9781108571401, read in the authors' online edition
https://tor-lattimore.com/downloads/book/book.pdf, whose page numbers differ from the print
edition's; Hoeffding's inequality (5.8) in Note 4 of §5.4, p. 80, for the probability of each
term.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf. In the proof of Lemma 8 (§6,
p. 372) the source sums such probabilities over the numbers of draws beyond a cutoff, each bounded
through the Bernoulli divergence; it does not state the bound above, and the constant $C$ is not
one of the source's. -/
theorem exists_sum_measureReal_lt_stackRate_le (p : Fin k → unitInterval) (i : Fin k)
    {η : unitInterval} (hη : p i < η) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Icc 1 n,
      (UCB.stackLaw (bernoulliBandit p)).real {x | η < stackRate i s x} ≤ C := by
  have he : (0 : ℝ) < η - p i := sub_pos.mpr (Subtype.coe_lt_coe.mpr hη)
  refine exists_sum_Icc_le (c := 2 * ((η : ℝ) - p i) ^ 2) (mul_pos two_pos (pow_pos he 2))
    fun s hs ↦ (measureReal_lt_stackRate_le p i hη hs).trans ?_
  exact le_mul_of_one_le_left (pow_nonneg (Real.exp_pos _).le _)
    (le_add_of_nonneg_left (Nat.cast_nonneg s))

end Cslib.MachineLearning.KLUCB
