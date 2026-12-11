/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SuccessiveElimination.Policy
public import CSLibExt.MachineLearning.SuccessiveElimination.Confidence
public import CSLibExt.MachineLearning.SuccessiveElimination.GapCutoff

/-!
# Fixed-confidence identification by successive elimination

The decision time is the end of a sampling phase. A phase draws once from each remaining
arm if there is more than one. A singleton is a recommendation, not a further sample.
-/

public section

open MeasureTheory Finset
open Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.SuccessiveElimination

variable {k : ℕ}

private theorem mean_mem_Icc_of_support (ν : StochasticBandit k) (i : Fin k)
    (h : ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1) : ν.mean i ∈ Set.Icc (0 : ℝ) 1 := by
  have hi : Integrable (fun y : ℝ ↦ y) (ν.law i) := by
    apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [h] with y hy
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
  constructor
  · exact integral_nonneg_of_ae (h.mono fun _ hy ↦ hy.1)
  · calc
      ν.mean i ≤ ∫ _, (1 : ℝ) ∂ν.law i :=
        integral_mono_ae hi (integrable_const _) (h.mono fun _ hy ↦ hy.2)
      _ = 1 := by simp

/-- **Fixed-confidence identification by successive elimination.** Consider $k\ge1$ arms whose
rewards lie almost surely in $[0,1]$, with means $\mu_i$ and a unique best arm $b$. For
$0<\delta<1$, use successive elimination with radius $r_t=\sqrt{\log(5kt^2/\delta)/t}$
after each active arm has been drawn $t$ times. Set $\Delta_i=\mu_b-\mu_i$.

For $i\ne b$, let $c_i=\lceil128\log(8k/(\delta\Delta_i))/\Delta_i^2\rceil$.
With probability at least $1-\delta$ over the independent reward stacks, all of the following
hold together. The best arm survives every phase. Each other arm $i$ is eliminated by phase
$c_i$ and is drawn at most $c_i$ times. By the largest such cutoff the only survivor is $b$;
the largest cutoff of an empty family is zero. Counting no draws after a singleton remains,
the number of draws through any phase is at most $2\sum_{i\ne b}c_i$, and for $k\ge2$ at most
$1028\sum_{i\ne b}\log(k/(\delta\Delta_i))/\Delta_i^2$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §2.1, p. 1082; §3.1,
Algorithm 3, p. 1086, and Theorem 8, pp. 1086–1087. The source gives the sample bound up to a
multiplicative constant; it does not specify these numerical cutoffs.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem exists_event_successiveElimination (ν : StochasticBandit k) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hsupp : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin k) (hb : ∀ i ≠ b, ν.mean i < ν.mean b) :
    ∃ E : Set (ℕ → Fin k → ℝ), MeasurableSet E ∧ 1 - δ ≤ (UCB.stackLaw ν).real E ∧
      ∀ x ∈ E,
        let q := fun t i ↦ UCB.empMean (fun m ↦ x m i) t
        let r := radius k δ
        let c := fun i ↦ gapCutoff (ν.mean b - ν.mean i) k δ
        (∀ t, b ∈ active q r t) ∧
        (∀ i ≠ b, i ∉ active q r (c i) ∧ ∀ T, armSamplesThrough q r T i ≤ c i) ∧
        (∀ t, (univ.erase b).sup c ≤ t → active q r t = {b}) ∧
        (∀ T, samplesThrough q r T ≤ 2 * ∑ i ∈ univ.erase b, c i) ∧
        (2 ≤ k → ∀ T, (samplesThrough q r T : ℝ) ≤ 1028 * ∑ i ∈ univ.erase b,
          Real.log (k / (δ * (ν.mean b - ν.mean i))) / (ν.mean b - ν.mean i) ^ 2) := by
  classical
  refine ⟨{x | IsConfidenceEvent ν δ x}, measurableSet_isConfidenceEvent ν δ,
    one_sub_le_measureReal_isConfidenceEvent hsupp hδ₀, ?_⟩
  intro x hx
  let c := fun i ↦ gapCutoff (ν.mean b - ν.mean i) k δ
  have hbest (j : Fin k) : ν.mean j ≤ ν.mean b := by
    rcases eq_or_ne j b with rfl | hj
    · exact le_rfl
    · exact (hb j hj).le
  have hc (i : Fin k) (hi : i ≠ b) : 0 < c i ∧ 4 * radius k δ (c i) ≤ ν.mean b - ν.mean i := by
    have hp := sub_pos.mpr (hb i hi)
    have hu : ν.mean b - ν.mean i ≤ 1 := by
      linarith [(mean_mem_Icc_of_support ν b (hsupp b)).2,
        (mean_mem_Icc_of_support ν i (hsupp i)).1]
    have hk : 1 ≤ k := (Nat.zero_le _).trans_lt b.isLt
    exact ⟨gapCutoff_pos hp hu hδ₀ hδ₁.le hk,
      four_mul_sqrt_log_div_le_of_gapCutoff_le hp hδ₀ hδ₁.le (t := c i) le_rfl⟩
  have htotal := samplesThrough_le_two_mul_sum hbest hx c hc
  refine ⟨mem_active_of_forall_le hbest hx, fun i hi ↦ ?_,
    fun t ht ↦ active_eq_singleton hbest hx c hc ht, htotal, fun hk T ↦ ?_⟩
  · exact ⟨notMem_active_of_four_mul_le hbest hx (hc i hi).1 (hc i hi).2,
      armSamplesThrough_le_cutoff hbest hx (hc i hi).1 (hc i hi).2⟩
  · have hj (i : Fin k) (hi : i ∈ univ.erase b) :
          (c i : ℝ) ≤ 514 * Real.log (k / (δ * (ν.mean b - ν.mean i))) /
            (ν.mean b - ν.mean i) ^ 2 := by
      have hp := sub_pos.mpr (hb i (mem_erase.mp hi).1)
      have hu : ν.mean b - ν.mean i ≤ 1 := by
        linarith [(mean_mem_Icc_of_support ν b (hsupp b)).2,
          (mean_mem_Icc_of_support ν i (hsupp i)).1]
      exact gapCutoff_le_of_two_le hp hu hδ₀ hδ₁.le hk
    have hs := Finset.sum_le_sum hj
    have hbound := (Nat.cast_le (α := ℝ)).mpr (htotal T)
    push_cast at hbound
    simp_rw [mul_div_assoc] at hs
    rw [← Finset.mul_sum] at hs
    linarith

/-- **Declaring a winner between two treatments by successive elimination.** Let $b$ and $a$ be
arms of a two-arm experiment with rewards in $[0,1]$ and means $\mu_b>\mu_a$. Write
$D=\mu_b-\mu_a$ and take $0<\delta<1$. With probability at least $1-\delta$, the better arm
remains at every phase. By $c=\lceil128\log(16/(\delta D))/D^2\rceil$ samples per
arm the only survivor is $b$, and no more than $2c$ draws are taken before stopping. The
confidence is over independent reward stacks; it is not a statement about a fixed sample split.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3,
p. 1086, and Theorem 8, pp. 1086–1087, specialized to two arms. The source does not
give this numerical cutoff.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem exists_event_two_arms (ν : StochasticBandit 2) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hsupp : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1)
    {b a : Fin 2} (hba : ν.mean a < ν.mean b) :
    ∃ E : Set (ℕ → Fin 2 → ℝ), MeasurableSet E ∧ 1 - δ ≤ (UCB.stackLaw ν).real E ∧
      ∀ x ∈ E,
        let q := fun t i ↦ UCB.empMean (fun m ↦ x m i) t
        let r := radius 2 δ
        let c := gapCutoff (ν.mean b - ν.mean a) 2 δ
        (∀ t, b ∈ active q r t) ∧ active q r c = {b} ∧
        ∀ T, samplesThrough q r T ≤ 2 * c := by
  classical
  have hab : a ≠ b := fun e ↦ hba.ne (congrArg ν.mean e)
  have he : (univ : Finset (Fin 2)).erase b = {a} := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  have hbest (i : Fin 2) (hi : i ≠ b) : ν.mean i < ν.mean b := by
    have hm : i ∈ univ.erase b := by simp [hi]
    rw [he, mem_singleton] at hm
    simpa only [hm] using hba
  obtain ⟨E, hE, hP, h⟩ := exists_event_successiveElimination ν hδ₀ hδ₁ hsupp b hbest
  refine ⟨E, hE, hP, fun x hx ↦ ?_⟩
  obtain ⟨hs, -, hw, hc, -⟩ := h x hx
  exact ⟨hs, hw _ (by simp [he]), fun T ↦ by simpa [he] using hc T⟩

private theorem measureReal_le_canonicalLaw_of_detRun_mem {ν : StochasticBandit k} {π : Policy k}
    {n : ℕ} {f : (s : ℕ) → History k s → Fin k} (hf : ∀ s, Measurable (f s))
    (hπ : ∀ s, π.kernel s = ProbabilityTheory.Kernel.deterministic (f s) (hf s))
    {E : Set (ℕ → Fin k → ℝ)} {B : Set (History k n)} (hB : MeasurableSet B)
    (hEB : ∀ x ∈ E, detRun f x n ∈ B) :
    (UCB.stackLaw ν).real E ≤ (canonicalLaw ν π n).real B := by
  have hm : Measurable (fun x : ℕ → Fin k → ℝ ↦ (x, detRun f x n)) :=
    measurable_id.prodMk (measurable_detRun hf n)
  have hmap := map_snd_rewardStackLaw ν π n
  rw [rewardStackLaw_eq_map_detRun ν π hf hπ n, Measure.map_map measurable_snd hm] at hmap
  have e : (UCB.stackLaw ν).map (fun x ↦ detRun f x n) = canonicalLaw ν π n := hmap
  rw [← e]
  change _ ≤ (((UCB.stackLaw ν).map _) B).toReal
  rw [Measure.map_apply (measurable_detRun hf n) hB]
  exact measureReal_mono (μ := UCB.stackLaw ν) hEB

/-- **Declaring the best arm from the observed history.** Let $b$ be the unique best of $k\ge1$
arms with reward laws supported on $[0,1]$, and let $0<\delta<1$. For each other arm $i$, write
$D_i=\mu_b-\mu_i$ for its mean gap and set $c_i=\lceil128\log(8k/(\delta D_i))/D_i^2\rceil$.

Let $B=2\sum_{i\ne b}c_i$. At every fixed horizon $n\ge B$, under the canonical history law of
successive elimination with radius $\sqrt{\log(5kt^2/\delta)/t}$ once each arm in play has been
drawn $t\ge1$ times, the following joint event has probability at least $1-\delta$: the procedure
has stopped, recommends $b$, and has taken at most $B$ samples. History entries after stopping
replay the chosen arm and do not count toward this budget. With one arm $B=0$ and no sample is
required.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3,
p. 1086, and Theorem 8, pp. 1086–1087. The source gives a high-probability order bound, not this
numerical budget.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI: 10.1017/9781108571401; §33.2, Definition 33.4, p. 406 in the authors’ online edition
(soundness of a stopping and recommendation rule at confidence level $\delta$). The source does
not state this result. <https://tor-lattimore.com/downloads/book/book.pdf> -/
theorem one_sub_le_measureReal_stopped_best [NeZero k] (ν : StochasticBandit k) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hsupp : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin k) (hb : ∀ i ≠ b, ν.mean i < ν.mean b) :
    let B := 2 * ∑ i ∈ univ.erase b, gapCutoff (ν.mean b - ν.mean i) k δ
    let r := radius k δ
    ∀ n ≥ B, 1 - δ ≤ (canonicalLaw ν (sePolicy r) n).real
      {h | IsStopped r h ∧ seArm r h = b ∧ seSamples r h ≤ B} := by
  classical
  let c := fun i ↦ gapCutoff (ν.mean b - ν.mean i) k δ
  let B := 2 * ∑ i ∈ univ.erase b, c i
  let r := radius k δ
  change ∀ n ≥ B, 1 - δ ≤ (canonicalLaw ν (sePolicy r) n).real
    {h | IsStopped r h ∧ seArm r h = b ∧ seSamples r h ≤ B}
  intro n hn
  have hm : MeasurableSet {h : History k n | IsStopped r h ∧ seArm r h = b ∧ seSamples r h ≤ B} :=
    (measurableSet_isStopped r n).inter ((measurable_seArm r n (measurableSet_singleton b)).inter
      (measurableSet_le (measurable_seSamples r n) measurable_const))
  obtain ⟨E, -, hP, hG⟩ := exists_event_successiveElimination ν hδ₀ hδ₁ hsupp b hb
  refine hP.trans (measureReal_le_canonicalLaw_of_detRun_mem (measurable_seArm r)
    (sePolicy_kernel r) hm fun x hx ↦ ?_)
  let q := fun t i ↦ UCB.empMean (fun m ↦ x m i) t
  let last := (univ.erase b).sup c
  obtain ⟨-, -, hwin, hcnt, -⟩ := hG x hx
  have hw : active q r last = {b} := hwin last le_rfl
  have hc : samplesThrough q r last ≤ B := hcnt last
  have ⟨hs, he, ha⟩ := isStopped_seRun r x (c := last) (n := n)
    (show (active q r last).card ≤ 1 by simp [hw]) (hc.trans hn)
  exact ⟨hs, ha b (show b ∈ active q r last by simp [hw]), he.le.trans hc⟩

/-- **Choosing between two treatments from the observed history.** Let $a$ and $b$ be the arms of
an experiment with rewards in $[0,1]$ almost surely and means $\mu_a<\mu_b$. For $0<\delta<1$
and $D=\mu_b-\mu_a$, set $B=2\lceil128\log(16/(\delta D))/D^2\rceil$. At any fixed horizon
$n\ge B$, under the canonical law of successive elimination with confidence parameter $\delta$,
the probability that the procedure has stopped, recommends $b$, and has used at most $B$ samples
is at least $1-\delta$. The radius after each surviving arm has been sampled $t\ge1$ times is
$\sqrt{\log(10t^2/\delta)/t}$; any rounds replayed after stopping do not count as samples.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3,
p. 1086, and Theorem 8, pp. 1086–1087, specialized to two arms. The source does not
specify this numerical budget.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem one_sub_le_measureReal_stopped_best_two_arms (ν : StochasticBandit 2) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hsupp : ∀ i, ∀ᵐ y ∂ν.law i, y ∈ Set.Icc (0 : ℝ) 1)
    {b a : Fin 2} (hba : ν.mean a < ν.mean b) :
    let B := 2 * gapCutoff (ν.mean b - ν.mean a) 2 δ
    let r := radius 2 δ
    ∀ n ≥ B, 1 - δ ≤ (canonicalLaw ν (sePolicy r) n).real
      {h | IsStopped r h ∧ seArm r h = b ∧ seSamples r h ≤ B} := by
  classical
  have hab : a ≠ b := fun e ↦ hba.ne (congrArg ν.mean e)
  have he : (univ : Finset (Fin 2)).erase b = {a} := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  have hbest (i : Fin 2) (hi : i ≠ b) : ν.mean i < ν.mean b := by
    have hm : i ∈ univ.erase b := by simp [hi]
    rw [he, mem_singleton] at hm
    simpa only [hm] using hba
  simpa only [he, sum_singleton] using one_sub_le_measureReal_stopped_best ν hδ₀ hδ₁ hsupp b hbest

end Cslib.MachineLearning.SuccessiveElimination
