/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ExponentialMemoryless
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timers preserving the law under sharp restart

A failed trial costs exactly one period. A trial completing at the timer succeeds. The
measure on finite times records each possible number of failed trials separately; if one
attempt has zero success probability, this measure is zero, not a point mass at zero.
We compare the measure, not just its mean, with the original law.
-/

noncomputable section

namespace ProbabilityTheory.RestartPeriod

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

/-- **Completion-time measure with a deterministic restart period.** Given a measure $\mu$
on $\mathbb R$ and a real $a$, each term translates the restriction of $\mu$ to
$(-\infty,a]$ by $na$ and scales it by $\mu((a,\infty))^n$, for $n=0,1,\ldots$.
For a positive lifetime and timer $a>0$, this counts first success after $n$ failed
independent attempts. Noncompletion contributes no mass on the real time axis.

Source: I. Eliazar and S. Reuveni, *Tail-behavior roadmap for sharp restart*,
[§2, (1), p. 4; §3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=4), for the
independent trials and their block survival formula. The measure formulation is given here. -/
@[expose] public def restarted (μ : Measure ℝ) (a : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ μ (Ioi a) ^ n • (μ.restrict (Iic a)).map (fun x : ℝ ↦ n * a + x)

/-- **Law-preserving restart timers.** For a measure on the reals, these are the positive
timers at which the restarted finite-time measure equals the input measure.

Source: Eliazar and Reuveni, [§4, fixed points, p. 7](https://arxiv.org/pdf/2004.09289v2#page=7). -/
@[expose] public def fixedTimers (μ : Measure ℝ) : Set ℝ := {a | 0 < a ∧ restarted μ a = μ}

private abbrev S (μ : Measure ℝ) (t : ℝ) := μ.real (Ioi t)
private abbrev Shift (μ : Measure ℝ) (a : ℝ) := ∀ t ≥ 0, S μ (t + a) = S μ t * S μ a

private lemma cdf_sum (μ : Measure ℝ) (a t : ℝ) :
    restarted μ a (Iic t) = ∑' n : ℕ, μ (Ioi a) ^ n * μ (Iic (min (t - n * a) a)) := by
  rw [restarted, Measure.sum_apply _ measurableSet_Iic]; apply tsum_congr; intro n
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop))]
  congr 2; ext x; simp [le_min_iff]

private lemma base_cdf {μ : Measure ℝ} (supp : μ (Iic 0) = 0) {a t : ℝ} (ha : 0 < a) (ht : t < a) :
    restarted μ a (Iic t) = μ (Iic t) := by
  rw [cdf_sum, tsum_eq_single 0]
  · simp [min_eq_left ht.le]
  · intro n hn
    have one : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have big : a ≤ (n : ℝ) * a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right one ha.le
    have non : min (t - (n : ℝ) * a) a ≤ 0 := (min_le_left ..).trans (by linarith)
    rw [measure_mono_null (Iic_subset_Iic.mpr non) supp, mul_zero]

private lemma next_cdf (μ : Measure ℝ) {a t : ℝ} (ht : 0 ≤ t) :
    restarted μ a (Iic (t + a)) = μ (Iic a) + μ (Ioi a) * restarted μ a (Iic t) := by
  rw [cdf_sum, cdf_sum,
    tsum_eq_zero_add' (f := fun n : ℕ ↦ μ (Ioi a) ^ n * μ (Iic (min (t + a - n * a) a)))
      CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul,
    min_eq_right (le_add_of_nonneg_left ht)]
  congr 1; apply tsum_congr; intro n
  rw [pow_succ', Nat.cast_add_one, mul_assoc,
    show t + a - ((n : ℝ) + 1) * a = t - (n : ℝ) * a by ring]

private lemma univ_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    restarted μ a univ = (μ (Iic a))⁻¹ * μ (Iic a) := by
  rw [restarted, Measure.sum_apply _ MeasurableSet.univ]
  have e (n : ℕ) : (μ.restrict (Iic a)).map (fun x : ℝ ↦ n * a + x) univ = μ (Iic a) := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
  simp only [smul_apply, smul_eq_mul, e]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ← prob_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

private instance finite_restarted (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsFiniteMeasure (restarted μ a) := by
  constructor; rw [univ_mass]; by_cases h : μ (Iic a) = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top μ _)]; simp

/-- **Realization by independent attempts.** For independent measurable real variables
$X_0,X_1,\ldots$ of common law $\mu$, a real timer $a$, and a measurable set $E$, the
restarted mass of $E$ is the probability that for some $n$ all earlier $X_i$ exceed $a$,
$X_n\le a$, and $na+X_n\in E$. Thus a tie counts as a success.

Source: Eliazar and Reuveni, [§2, (1), p. 4](https://arxiv.org/pdf/2004.09289v2#page=4),
for the independent trials with positive durations and timer. -/
public theorem restarted_apply_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure ℝ) (X : ℕ → Ω → ℝ) (ind : iIndepFun X P) (law : ∀ n, MeasurePreserving (X n) P μ)
    (a : ℝ) {E : Set ℝ} (he : MeasurableSet E) : restarted μ a E =
      P (⋃ n : ℕ, {ω | (∀ i < n, a < X i ω) ∧ X n ω ≤ a ∧ (n : ℝ) * a + X n ω ∈ E}) := by
  classical
  let cut (n : ℕ) := (fun x : ℝ ↦ (n : ℝ) * a + x) ⁻¹' E ∩ Iic a
  let A (n : ℕ) := {ω | (∀ i < n, a < X i ω) ∧ X n ω ≤ a ∧ (n : ℝ) * a + X n ω ∈ E}
  have mc n : MeasurableSet (cut n) := (he.preimage (by fun_prop)).inter measurableSet_Iic
  have eq n : A n = ⋂ i ∈ Finset.range (n + 1), X i ⁻¹' (if i = n then cut n else Ioi a) := by
    ext ω; simp only [A, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage]
    constructor
    · rintro ⟨fail, ok, e⟩ i hi; by_cases same : i = n
      · subst i; exact (ite_eq_left rfl) ▸ ⟨e, ok⟩
      · rw [ite_eq_right same]; exact fail i (by omega)
    · intro H; have endpt := H n (Nat.lt_succ_self _); rw [ite_eq_left rfl] at endpt
      refine ⟨fun i hi ↦ ?_, endpt.2, endpt.1⟩
      have v := H i (Nat.lt_succ_of_lt hi); rwa [ite_eq_right hi.ne] at v
  have meas (n i : ℕ) : MeasurableSet (if i = n then cut n else Ioi a) := by
    split <;> first | exact mc n | exact measurableSet_Ioi
  have each n : P (A n) = μ (Ioi a) ^ n * μ (cut n) := by
    rw [eq, ind.measure_inter_preimage_eq_mul _ (fun i _ ↦ meas n i), Finset.prod_range_succ]
    simp_rw [(law _).measure_preimage (meas _ _).nullMeasurableSet]; simp only [ite_true]
    rw [(law n).measure_preimage (mc n).nullMeasurableSet]
    congr 1; trans ∏ _i ∈ Finset.range n, μ (Ioi a)
    · apply Finset.prod_congr rfl; intro i hi; rw [ite_eq_right (Finset.mem_range.mp hi).ne]
    · simp
  have dis : Pairwise (Disjoint on A) := by
    intro i j ne; apply disjoint_left.mpr; intro ω hi hj
    rcases lt_or_gt_of_ne ne with h | h
    · exact hi.2.1.not_gt (hj.1 i h)
    · exact hj.2.1.not_gt (hi.1 j h)
  change restarted μ a E = P (⋃ n, A n)
  have mA n : MeasurableSet (A n) := eq n ▸ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ (law i).measurable (meas n i)
  rw [restarted, Measure.sum_apply _ he, measure_iUnion dis mA]
  apply tsum_congr; intro n; rw [smul_apply, smul_eq_mul, each, Measure.map_apply (by fun_prop) he,
    Measure.restrict_apply (he.preimage (by fun_prop))]

/-- **When the restarted law is proper.** For a probability input, the finite-time
completion measure has mass one exactly when one attempt has a positive chance of
completion by the timer (including a tie).

Source: derived from the independent trials in Eliazar and Reuveni,
[§§2–3, pp. 4–5](https://arxiv.org/pdf/2004.09289v2#page=5), allowing gaps in the support. -/
public theorem proper_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (restarted μ a) ↔ 0 < μ (Iic a) := by
  rw [isProbabilityMeasure_iff, univ_mass]; by_cases h : μ (Iic a) = 0
  · simp [h]
  · simp [ENNReal.inv_mul_cancel h (measure_ne_top μ _), pos_iff_ne_zero, h]

private lemma cdf_step_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (a t : ℝ) :
    μ (Iic (t + a)) = μ (Iic a) + μ (Ioi a) * μ (Iic t) ↔ S μ (t + a) = S μ t * S μ a := by
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ _, ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)⟩),
    ENNReal.toReal_add (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _)),
    ENNReal.toReal_mul]
  simp only [← measureReal_def, survival_eq_one_sub_cdf, cdf_eq_real, S]
  ring_nf; constructor <;> intro h <;> linarith

/-- **One-shift test for preserving the full law.** A positive timer $a$ preserves the law
of a strictly positive lifetime exactly when $S(t+a)=S(t)S(a)$ for every $t\ge0$, where
$S(t)=P(T>t)$. This test uses neither a density nor a hazard rate.

Source: Eliazar and Reuveni,
[§3, (2), p. 5; §4, (5), p. 7](https://arxiv.org/pdf/2004.09289v2#page=5),
for the block survival law and, when a hazard is defined, its periodicity criterion.
The one-shift equivalence for arbitrary strictly positive laws is derived here. -/
public theorem fixed_iff_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    {a : ℝ} (ha : 0 < a) : a ∈ fixedTimers μ ↔
      ∀ t ≥ 0, μ.real (Ioi (t + a)) = μ.real (Ioi t) * μ.real (Ioi a) := by
  change (0 < a ∧ restarted μ a = μ) ↔ Shift μ a
  refine ⟨fun ⟨_, h⟩ t ht ↦ (cdf_step_iff μ a t).mp ?_, fun sh ↦ ⟨ha, ?_⟩⟩
  · simpa only [h] using next_cdf μ (a := a) ht
  apply Measure.ext_of_Iic; intro t
  by_cases lt : t < a
  · exact base_cdf supp ha lt
  have non : 0 ≤ t := ha.le.trans (le_of_not_gt lt)
  let n := ⌊t / a⌋₊
  let u := t - n * a
  have low : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg non ha.le)))
  have high : u < a := by
    have := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t / a)); dsimp [u, n]; linarith
  have all (k : ℕ) : restarted μ a (Iic ((k : ℝ) * a + u)) = μ (Iic ((k : ℝ) * a + u)) := by
    induction k with
    | zero => simpa using base_cdf supp ha high
    | succ k ih =>
      have r : ((k + 1 : ℕ) : ℝ) * a + u = ((k : ℝ) * a + u) + a := by push_cast; ring
      rw [r, next_cdf μ (by positivity), ih, (cdf_step_iff μ a _).mpr (sh _ (by positivity))]
  simpa [u] using all n

private lemma s0 (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0) : S μ 0 = 1 := by
  rw [S, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  simp [measureReal_def, supp]

private lemma shift_add {μ : Measure ℝ} {a b : ℝ} (ha : 0 ≤ a) (u : Shift μ a) (v : Shift μ b) :
    Shift μ (a + b) := by
  intro t ht; rw [← add_assoc, v _ (add_nonneg ht ha), u t ht, v a ha, mul_assoc]

private lemma shift_sub {μ : Measure ℝ} {a b : ℝ} (h : b ≤ a) (nz : S μ b ≠ 0)
    (u : Shift μ a) (v : Shift μ b) : Shift μ (a - b) := by
  intro t ht
  apply mul_right_cancel₀ nz
  calc S μ (t + (a - b)) * S μ b = S μ (t + a) := by
         rw [← v _ (add_nonneg ht (sub_nonneg.mpr h))]; congr 1; ring
       _ = S μ t * S μ a := u t ht
       _ = (S μ t * S μ (a - b)) * S μ b := by
         rw [mul_assoc, ← v _ (sub_nonneg.mpr h), sub_add_cancel]

private lemma shift_blocks {μ : Measure ℝ} {a : ℝ} (ha : 0 ≤ a) (h : Shift μ a) (n : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    S μ ((n : ℝ) * a + u) = S μ a ^ n * S μ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show ((n : ℝ) + 1) * a + u = ((n : ℝ) * a + u) + a by ring,
      h _ (by positivity), ih, pow_succ]; ring

/-- **Block survival and idempotence.** Let $T$ be a lifetime with $P(T>0)=1$,
write $S(t)=P(T>t)$, and let $a>0$ satisfy $P(T\le a)>0$. After restart the probability
of exceeding $na+u$ is $S(a)^n S(u)$ for every integer $n\ge0$ and $0\le u<a$.
Restarting the resulting law once more at $a$ leaves it unchanged.

Source: Eliazar and Reuveni, [§3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=5),
for block survival by independence; they attribute the formula to Barlow and Proschan
in preventive maintenance (their ref. 57). Idempotence is derived here without a hazard
or density. -/
public theorem block_survival_and_fixed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supp : μ (Iic 0) = 0)
    {a : ℝ} (ha : 0 < a) (success : 0 < μ (Iic a)) : a ∈ fixedTimers (restarted μ a) ∧
    ∀ n : ℕ, ∀ u ∈ Ico 0 a, (restarted μ a).real (Ioi ((n : ℝ) * a + u)) =
      μ.real (Ioi a) ^ n * μ.real (Ioi u) := by
  let L := restarted μ a
  have prob : IsProbabilityMeasure L := (proper_iff μ a).mpr success
  have z : L (Iic 0) = 0 := (base_cdf supp ha ha).trans supp
  have c : L (Iic a) = μ (Iic a) := by
    have e := next_cdf μ (a := a) (t := 0) le_rfl
    change L (Iic (0 + a)) = μ (Iic a) + μ (Ioi a) * L (Iic 0) at e; simpa [z] using e
  have tail_eq (t) (h : L (Iic t) = μ (Iic t)) : L (Ioi t) = μ (Ioi t) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, h]
  have q := tail_eq a c
  have sh : Shift L a := by
    intro t ht; apply (cdf_step_iff L a t).mp; rw [q, c]; exact next_cdf μ ht
  refine ⟨(fixed_iff_shift L z ha).mpr sh, fun n u hu ↦ ?_⟩
  change S L ((n : ℝ) * a + u) = _; rw [shift_blocks ha.le sh n hu.1]
  simp only [S, measureReal_def, q, tail_eq u (base_cdf supp ha hu.2)]

private def periodGroup (μ : Measure ℝ) (base : S μ 0 = 1)
    (pos : ∀ a ≥ 0, 0 < S μ a) : AddSubgroup ℝ where
  carrier := {x | Shift μ |x|}
  zero_mem' := by change Shift μ |0|; rw [abs_zero]; intro t ht; simp [base]
  neg_mem' := by intro x hx; change Shift μ |-x|; rwa [abs_neg]
  add_mem' := by
    intro x y hx hy
    change Shift μ |x| at hx; change Shift μ |y| at hy; change Shift μ |x + y|
    have diff {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (u : Shift μ a) (v : Shift μ b) :
        Shift μ |a - b| := by
      rcases le_total b a with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact shift_sub h (pos _ b0).ne' u v
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact shift_sub h (pos _ a0).ne' v u
    rcases le_total 0 x with x0 | x0 <;> rcases le_total 0 y with y0 | y0
    · rw [abs_of_nonneg x0] at hx; rw [abs_of_nonneg y0] at hy
      rw [abs_of_nonneg (add_nonneg x0 y0)]; exact shift_add x0 hx hy
    · rw [abs_of_nonneg x0] at hx; rw [abs_of_nonpos y0] at hy
      simpa only [sub_neg_eq_add] using diff x0 (neg_nonneg.mpr y0) hx hy
    · rw [abs_of_nonpos x0] at hx; rw [abs_of_nonneg y0] at hy
      simpa only [sub_neg_eq_add, add_comm y x] using diff y0 (neg_nonneg.mpr x0) hy hx
    · rw [abs_of_nonpos x0] at hx; rw [abs_of_nonpos y0] at hy
      rw [abs_of_nonpos (add_nonpos x0 y0), neg_add]; exact shift_add (neg_nonneg.mpr x0) hx hy

private lemma rightS (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    ContinuousWithinAt (S μ) (Ici a) a := by
  have eq : S μ = fun t ↦ 1 - cdf μ t := funext (survival_eq_one_sub_cdf μ)
  rw [eq]; exact continuousWithinAt_const.sub ((cdf μ).right_continuous a)

private lemma dense_exp (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    (pos : ∀ a ≥ 0, 0 < S μ a) (D : Dense (periodGroup μ (s0 μ supp) pos : Set ℝ)) :
    ∃ r > 0, μ = expMeasure r := by
  have sh (a : ℝ) (ha : 0 ≤ a) : Shift μ a := by
    intro t ht; by_contra ne
    let F x := S μ (t + x) - S μ t * S μ x
    have cont : ContinuousWithinAt F (Ici a) a :=
      ((rightS μ (t + a)).comp (continuous_const.add continuous_id).continuousWithinAt
        (fun x hx ↦ show t + a ≤ t + x by gcongr; exact hx)).sub
        (continuousWithinAt_const.mul (rightS μ a))
    have U : {x | F x ≠ 0} ∈ 𝓝[≥] a :=
      cont.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds (sub_ne_zero.mpr ne))
    obtain ⟨b, hb, incl⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp U
    obtain ⟨x, mem, hx⟩ := D.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
    change Shift μ |x| at mem; rw [abs_of_nonneg (ha.trans hx.1.le)] at mem
    exact (incl ⟨hx.1.le, hx.2⟩) (sub_eq_zero.mpr (mem t ht))
  have M := (memoryless_iff_dirac_zero_or_expMeasure μ
    (measure_mono_null Iio_subset_Iic_self supp)).mp
    (fun s t hs ht ↦ sh t ht s hs)
  exact M.resolve_left (fun eq ↦ by subst μ; simp at supp)

private lemma exp_fixed {μ : Measure ℝ} [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    (expLaw : ∃ r > 0, μ = expMeasure r) : fixedTimers μ = Ioi 0 := by
  have M := (memoryless_iff_dirac_zero_or_expMeasure μ
    (measure_mono_null Iio_subset_Iic_self supp)).mpr (.inr expLaw)
  ext a; refine ⟨fun h ↦ h.1, fun ha ↦
     (fixed_iff_shift μ supp ha).mpr (fun t ht ↦ M t a ht (show 0 < a from ha).le)⟩

/-- **Classification of law-preserving timers for unbounded lifetimes.** If the lifetime
is strictly positive and its survival probability is positive at every finite time, the
fixed-timer set is empty, consists of all positive integer multiples of a least timer,
or is the whole positive half-line. The last case occurs exactly for an exponential law.

Source: Eliazar and Reuveni, [§4, (5), p. 7](https://arxiv.org/pdf/2004.09289v2#page=7),
for the single-timer fixed points with periodic hazards and the exponential all-timer case.
The classification of the entire timer set, including atomic laws, is proved here. -/
public theorem fixed_timer_classification (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supp : μ (Iic 0) = 0) (pos : ∀ a ≥ 0, 0 < μ.real (Ioi a)) :
    ((∃ r > 0, μ = expMeasure r) ↔ fixedTimers μ = Ioi 0) ∧
    (fixedTimers μ = Ioi 0 ∨ fixedTimers μ = ∅ ∨ ∃ d > 0, IsLeast (fixedTimers μ) d ∧
      ∀ a : ℝ, a ∈ fixedTimers μ ↔ ∃ n : ℕ, 0 < n ∧ a = n * d) := by
  let G := periodGroup μ (s0 μ supp) pos
  have mem {a : ℝ} (ha : 0 < a) : a ∈ fixedTimers μ ↔ a ∈ G := by
    change _ ↔ Shift μ |a|; rw [abs_of_pos ha]; exact fixed_iff_shift μ supp ha
  constructor
  · refine ⟨exp_fixed supp, fun all ↦ ?_⟩
    apply dense_exp μ supp pos
    suffices e : (G : Set ℝ) = univ by rw [e]; exact dense_univ
    ext x; simp only [mem_univ, iff_true]; change Shift μ |x|
    by_cases z : x = 0
    · subst x; exact G.zero_mem
    · exact (fixed_iff_shift μ supp (abs_pos.mpr z)).mp (all ▸ abs_pos.mpr z)
  rcases G.dense_or_isCyclic with h | h
  · exact Or.inl (exp_fixed supp (dense_exp μ supp pos h))
  right
  obtain ⟨g, hg⟩ := G.isAddCyclic_iff_exists_zmultiples_eq.mp h
  let d := |g|
  have gen : AddSubgroup.zmultiples d = G := by simpa [d, zmultiples_abs] using hg
  by_cases z : d = 0
  · left; apply Set.eq_empty_iff_forall_notMem.mpr; intro a h
    have am := (mem h.1).mp h
    rw [← gen, z, AddSubgroup.mem_zmultiples_iff] at am
    obtain ⟨i, e⟩ := am; have am : a = 0 := by simpa using e.symm
    exact h.1.ne' am
  right; have hd : 0 < d := lt_of_le_of_ne (abs_nonneg g) (Ne.symm z)
  have eq (a : ℝ) : a ∈ fixedTimers μ ↔ ∃ n : ℕ, 0 < n ∧ a = n * d := by
    constructor
    · intro h; have ha := h.1; have am := (mem ha).mp h
      rw [← gen, AddSubgroup.mem_zmultiples_iff] at am
      obtain ⟨i, eq⟩ := am; rw [zsmul_eq_mul] at eq
      have ip : 0 < i := by exact_mod_cast pos_of_mul_pos_left (eq ▸ ha) hd.le
      exact ⟨i.toNat, by omega, by
        rw [← eq]; congr 1; exact_mod_cast (Int.toNat_of_nonneg ip.le).symm⟩
    · rintro ⟨n, hn, rfl⟩; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      apply (mem (mul_pos hn' hd)).mpr; rw [← gen]; exact ⟨(n:ℤ), by simp [zsmul_eq_mul]⟩
  refine ⟨d, hd, ⟨(eq d).mpr ⟨1, by decide, by simp⟩, ?_⟩, eq⟩
  intro a h; obtain ⟨n, hn, rfl⟩ := (eq a).mp h
  exact le_mul_of_one_le_left hd.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne')

/-- **Two incommensurable fixed timers force an exponential law.** For a strictly
positive lifetime with unbounded support, preserving the law at positive timers $a,b$
with $a/b$ irrational suffices to preserve it at every positive timer.

Source: Eliazar and Reuveni, [§4, (5), p. 7](https://arxiv.org/pdf/2004.09289v2#page=7),
characterize fixed points with periodic hazards. The two-timer conclusion for arbitrary
strictly positive laws of unbounded support is derived here. -/
public theorem exponential_of_irrational_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supp : μ (Iic 0) = 0) (pos : ∀ t ≥ 0, 0 < μ.real (Ioi t)) {a b : ℝ}
    (ha : a ∈ fixedTimers μ) (hb : b ∈ fixedTimers μ) (irr : Irrational (a / b)) :
    (∃ r > 0, μ = expMeasure r) ∧ fixedTimers μ = Ioi 0 := by
  let G := periodGroup μ (s0 μ supp) pos
  have mem {t : ℝ} (h : t ∈ fixedTimers μ) : t ∈ G := by
    change Shift μ |t|; rw [abs_of_pos h.1]; exact (fixed_iff_shift μ supp h.1).mp h
  have le : AddSubgroup.closure ({a, b} : Set ℝ) ≤ G := (AddSubgroup.closure_le G).mpr (by
    intro t ht; rcases Set.mem_insert_iff.mp ht with rfl | rfl <;>
      first | exact mem ha | exact mem hb)
  have E := dense_exp μ supp pos ((dense_addSubgroupClosure_pair_iff.mpr irr).mono le)
  exact ⟨E, exp_fixed supp E⟩

private lemma zero_above (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (ab : a ≤ b)
    (zero : S μ a = 0) : S μ b = 0 := measureReal_mono_null (Ioi_subset_Ioi ab) zero

/-- **Fixed timers for a bounded lifetime.** For a strictly positive lifetime with a finite
upper bound almost surely, a positive timer preserves the law exactly when the lifetime
exceeds it with probability zero. In particular, a timer at an upper endpoint is fixed,
even if that endpoint carries an atom.

Source: derived here from the survival identity of Eliazar and Reuveni,
[§3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem bounded_fixed_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    (bounded : ∃ b : ℝ, μ (Ioi b) = 0) {a : ℝ} (ha : 0 < a) :
    a ∈ fixedTimers μ ↔ μ (Ioi a) = 0 := by
  rw [fixed_iff_shift μ supp ha, ← measureReal_eq_zero_iff]
  change Shift μ a ↔ S μ a = 0
  constructor
  · intro sh; obtain ⟨b, hb⟩ := bounded; obtain ⟨n, hn⟩ := exists_nat_ge (b / a)
    have top := zero_above μ ((div_le_iff₀ ha).mp hn)
      (show S μ b = 0 by simp [S, measureReal_def, hb])
    have H := shift_blocks ha.le sh n (u := 0) le_rfl
    rw [add_zero, s0 μ supp, mul_one, top] at H
    by_contra nz; exact (pow_ne_zero n nz) H.symm
  · intro z t ht; rw [z, mul_zero]; exact zero_above μ (le_add_of_nonneg_left ht) z

/-- **The least bounded-support timer is the essential upper endpoint.** If the strictly
positive input law is bounded above, its fixed timers form a closed ray $[b,\infty)$
with $b>0$. Here $b$ is the infimum of the nonnegative upper bounds holding almost surely.

Source: proved here for the deterministic restart model in Eliazar and Reuveni,
[§3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=5). -/
public theorem bounded_fixed_ray (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    (bounded : ∃ b : ℝ, μ (Ioi b) = 0) :
    let b := sInf {t : ℝ | 0 ≤ t ∧ μ (Ioi t) = 0}
    0 < b ∧ fixedTimers μ = Ici b := by
  let U := {t : ℝ | 0 ≤ t ∧ μ (Ioi t) = 0}
  let b := sInf U
  have up : U.Nonempty := by
    obtain ⟨t, h⟩ := bounded
    exact ⟨max 0 t, le_max_left .., measure_mono_null (Ioi_subset_Ioi (le_max_right ..)) h⟩
  have low : BddBelow U := ⟨0, fun _ h ↦ h.1⟩
  have b0 : 0 ≤ b := le_csInf up (fun _ h ↦ h.1)
  have after {x : ℝ} (hx : b < x) : μ (Ioi x) = 0 := by
    obtain ⟨u, hu, ux⟩ := exists_lt_of_csInf_lt up hx
    exact measure_mono_null (Ioi_subset_Ioi ux.le) hu.2
  have atb : S μ b = 0 := by
    by_contra ne
    obtain ⟨c, hc, sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((rightS μ b).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds ne))
    obtain ⟨y, by', yc⟩ := exists_between hc
    exact sub ⟨by'.le, yc⟩ (by simp only [S, measureReal_def, after by', ENNReal.toReal_zero])
  have bpos : 0 < b := lt_of_le_of_ne b0 (fun eq ↦ by
    rw [← eq, s0 μ supp] at atb; exact one_ne_zero atb)
  change 0 < b ∧ _; refine ⟨bpos, ?_⟩; ext x; constructor
  · intro h; exact csInf_le low ⟨h.1.le, (bounded_fixed_iff μ supp bounded h.1).mp h⟩
  · intro h; apply (bounded_fixed_iff μ supp bounded (bpos.trans_le h)).mpr
    exact ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp (zero_above μ h atb))

end ProbabilityTheory.RestartPeriod
