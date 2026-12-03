/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.BlockCounting
public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# A segregating site's frequency under a deterministic size history

Terhorst and Song, *Fundamental limits on the accuracy of demographic inference based on the
sample frequency spectrum*, PNAS 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112;
arXiv:1505.04228v1, §§2, 3.1–3.2. Time is backwards from the present. Kingman's homogeneous
block-counting process runs for `cumRate η t` units by physical time `t`. In the neutral
infinite-sites model with known ancestral type, the law at **one segregating site** weights
classes by their expected branch lengths, then normalizes. It is not an expectation of a
within-tree fraction, nor a law on count vectors from a fixed number of sites.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS KingmanBlockCounting

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

/-- Analytic domain for a finite expected tree length: positive size on nonnegative times,
locally integrable reciprocal size, and finite integrated survival even for the slowest
(two-lineage) first coalescence. No global bounds on population size are imposed. -/
structure Admissible (η : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < η t
  localRate : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => (η s)⁻¹) volume 0 t
  pairSurvival : IntegrableOn (fun t => Real.exp (-cumRate η t)) (Set.Ioi 0)

/-- Expected duration with `k` lineages among `n` samples (`2 ≤ k ≤ n`): the integral of
Tavaré's block-count probability at the cumulative pair rate, in physical time. In contrast,
`firstCoalMean η k` starts with `k` rather than `n` lineages. -/
def epochMean (η : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ∫ t in Set.Ioi 0, tavareProb n k (cumRate η t)

/-- Expected length subtending `b` of `n` leaves, for `1 ≤ b < n`: the Griffiths–Tavaré
spectrum with unit branch-length multiplier, evaluated at the time-changed epoch means. -/
def classLength (η : ℝ → ℝ) (n b : ℕ) : ℝ := variableSFS 2 n (epochMean η n) b

/-- Expected total tree length for `n ≥ 2`, summed over segregating classes only. The index
`b : Fin (n - 1)` denotes derived count `b + 1`, so neither fixed class occurs. -/
def totalLength (η : ℝ → ℝ) (n : ℕ) : ℝ := ∑ b : Fin (n - 1), classLength η n (b.val + 1)

/-- Frequency-class masses for one segregating site: normalize the *mean* class lengths.
These are probabilities for admissible histories and `n ≥ 2`; division by zero outside that
domain returns zero. -/
def siteMass (η : ℝ → ℝ) (n : ℕ) (b : Fin (n - 1)) : ℝ :=
  classLength η n (b.val + 1) / totalLength η n

/-- Discrete measure of the derived frequency at one segregating site. For admissible `η`
and `n ≥ 2` the lengths are positive and it is a probability measure. Outside that domain
the real integral and division are totalized; no probability interpretation is asserted. -/
def siteLaw (η : ℝ → ℝ) (n : ℕ) : Measure (Fin (n - 1)) :=
  ∑ b, ENNReal.ofReal (siteMass η n b) • Measure.dirac b

/-- Summing the site masses gives one whenever the total length is nonzero. -/
theorem sum_siteMass {η : ℝ → ℝ} {n : ℕ} (h : totalLength η n ≠ 0) :
    ∑ b, siteMass η n b = 1 := by
  simp only [siteMass, ← sum_div]
  exact div_self h

/-- The mass of a segregating class in the discrete measure is its normalized length
(as an extended nonnegative real). -/
theorem siteLaw_singleton (η : ℝ → ℝ) (n : ℕ) (b : Fin (n - 1)) :
    siteLaw η n {b} = ENNReal.ofReal (siteMass η n b) := by
  classical
  simp [siteLaw, Measure.dirac_apply', Set.indicator_apply]

/-- Positive class lengths give a probability law (in particular, no clipping of negative
masses and no mass at either monomorphic endpoint). -/
theorem isProbabilityMeasure_siteLaw_of_pos {η : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hc : ∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1)) :
    IsProbabilityMeasure (siteLaw η n) := by
  let b : Fin (n - 1) := ⟨0, by omega⟩
  have ht : 0 < totalLength η n := sum_pos' (fun i _ => (hc i).le) ⟨b, mem_univ b, hc b⟩
  have hq (i : Fin (n - 1)) : 0 ≤ siteMass η n i := (div_pos (hc i) ht).le
  constructor
  simpa [siteLaw, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i)] using
    congrArg ENNReal.ofReal (sum_siteMass ht.ne')

/-- In a two-leaf tree both branches subtend one leaf and persist to the first coalescence. -/
theorem classLength_two (η : ℝ → ℝ) : classLength η 2 1 = 2 * firstCoalMean η 2 := by
  have epoch : epochMean η 2 2 = firstCoalMean η 2 := by
    rw [epochMean, firstCoalMean_eq_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    norm_num [tavareProb, Nat.choose, Nat.descFactorial, Nat.ascFactorial, Nat.factorial]
    ring_nf
  norm_num [classLength, variableSFS, sfsKernel, epoch, Nat.choose]

/-- With a finite mean pair waiting time the two-lineage survival integral is strictly
positive. This rules out the zero value of an undefined real integral. -/
theorem firstCoalMean_two_pos {η : ℝ → ℝ} (h : Admissible η) : 0 < firstCoalMean η 2 := by
  rw [firstCoalMean_eq_integral]
  norm_num [Nat.choose]
  exact (integral_pos_iff_support_of_nonneg (fun t => (Real.exp_pos (-cumRate η t)).le)
    h.pairSurvival).2 (by simp [Function.support, Real.exp_ne_zero])

/-- With two sampled leaves the sole segregating frequency has mass one, not twice the
expected waiting time. -/
theorem siteMass_two {η : ℝ → ℝ} (h : Admissible η) (b : Fin (2 - 1)) : siteMass η 2 b = 1 := by
  have hpos := firstCoalMean_two_pos h
  simp [siteMass, totalLength, classLength_two, hpos.ne']

/-- The coefficient `W[n,b,m]` of the `m`-lineage survival integral in the expected class
length. The left and right eigenvectors of the block-counting generator expand its transition
kernel in exponentials; the Griffiths–Tavaré kernel weights its `k`-lineage state. The input
`m` is used for `2 ≤ m ≤ n`. Individual coefficients need not be nonnegative. -/
def classWeight (n b : ℕ) (m : Fin (n + 1)) : ℝ :=
  ∑ k : Fin (n + 1), if 2 ≤ k.val then sfsKernel n b k *
    (blockCountingRightEigen n (Fin.last n) m * blockCountingLeftEigen n m k) else 0

/-- Total tree-length coefficient `V[n,m]`, the sum of `W[n,b,m]` over segregating classes. -/
def treeWeight (n : ℕ) (m : Fin (n + 1)) : ℝ := ∑ b : Fin (n - 1), classWeight n (b.val + 1) m

/-- The source's inner product with a vector indexed by first-coalescence sample sizes
`2,…,n`. Lower indices of both inputs are ignored. -/
def pairSum (n : ℕ) (c : ℕ → ℝ) (w : Fin (n + 1) → ℝ) : ℝ :=
  ∑ m : Fin (n + 1), if 2 ≤ m.val then c m * w m else 0

/-- Directed one-segregating-site divergence in nats, from `η` to `ζ`, without mapping an
infinite divergence to zero. -/
def siteDivergence (η ζ : ℝ → ℝ) (n : ℕ) : EReal :=
  (InformationTheory.klDiv (siteLaw η n) (siteLaw ζ n)).toEReal

/-- Relative change in expected total tree length in the first-wait basis of equation (6).
The reference length in the denominator belongs to the first argument. -/
def relativeFirstWaitLength (η ζ : ℝ → ℝ) (n : ℕ) : ℝ :=
  pairSum n (fun m => firstCoalMean ζ m - firstCoalMean η m) (treeWeight n) / totalLength η n

/-- A nonempty finite piecewise-constant history satisfies the analytic assumptions of the
one-site law: its size has a finite positive upper bound, so pair survival is bounded by an
integrable exponential. -/
theorem piecewise_admissible {K : ℕ} (p : PiecewiseHistory K) (hK : 0 < K) :
    Admissible p.sizeFn := by
  refine ⟨fun _ ht => p.sizeFn_pos hK ht, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, hs, hs'⟩ := p.exists_piece hK ht
    exact (p.cumRate_piece j hj t hs (fun hj' => (hs' hj').le)).1
  · obtain ⟨_, B, _, hb⟩ := p.exists_le_sizeFn_le hK
    have hB := (p.sizeFn_pos hK (le_refl 0)).trans_le (hb 0 le_rfl).2
    have floor (t : ℝ) (ht : 0 ≤ t) : t * B⁻¹ ≤ cumRate p.sizeFn t := by
      obtain ⟨j, hj, hs, hs'⟩ := p.exists_piece hK ht
      have int := (p.cumRate_piece j hj t hs (fun hj' => (hs' hj').le)).1
      have h := intervalIntegral.integral_mono_on ht
        (f := fun _ : ℝ => B⁻¹) intervalIntegrable_const int
        (fun s hst => inv_anti₀ (p.sizeFn_pos hK hst.1) (hb s hst.1).2)
      simpa [cumRate] using h
    have mono : Monotone (fun t : ℝ => cumRate p.sizeFn (max t 0)) :=
      fun _ _ h => (p.cumRate_strictMonoOn hK).monotoneOn (le_max_right _ _)
        (le_max_right _ _) (max_le_max_right 0 h)
    have meas := (Real.measurable_exp.comp mono.measurable.neg).aestronglyMeasurable
      (μ := volume.restrict (Set.Ioi 0))
    refine (exp_neg_integrableOn_Ioi 0 (inv_pos.mpr hB)).mono' (meas.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [max_eq_left (le_of_lt ht)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith [floor t (le_of_lt ht), mul_comm t B⁻¹]

/-- The common grid and sizes for Terhorst and Song's family `F_{I,J}`. There are `I`
recent epochs and `J` older epochs, numbered starting at zero. Only starts below `I+J`
and recent sizes below `I` are used. The final epoch is infinite. -/
structure BottleneckFamily (I J : ℕ) where
  recent_pos : 0 < I
  older_pos : 0 < J
  start : ℕ → ℝ
  start_zero : start 0 = 0
  start_lt : ∀ j, j + 1 < I + J → start j < start (j + 1)
  recentSize : ℕ → ℝ
  size_pos : ∀ j < I, 0 < recentSize j
  smallest : ∀ j < I, recentSize (I - 1) ≤ recentSize j
  height : ℝ
  above : recentSize (I - 1) < height
  delta : ℝ
  delta_pos : 0 < delta
namespace BottleneckFamily

variable {I J : ℕ}

/-- The auxiliary equal-spacing convention in §3.2 of Terhorst and Song: all *finite*
older epochs have the same positive duration. The final epoch is infinite. The clock and
first-wait estimates below do not require this convention. -/
def EquallySpaced (F : BottleneckFamily I J) : Prop :=
  ∃ spacing : ℝ, 0 < spacing ∧
    ∀ j, I ≤ j → j + 1 < I + J → F.start (j + 1) - F.start j = spacing

/-- Bottleneck size (the last of the common recent sizes). -/
def epsilon (F : BottleneckFamily I J) : ℝ := F.recentSize (I - 1)

/-- Duration in physical time, not the time elapsed on the coalescent clock. -/
def duration (F : BottleneckFamily I J) : ℝ := F.start I - F.start (I - 1)

/-- Number of upward jumps, including the decision at the first post-bottleneck epoch,
through the zero-based older epoch `r`. -/
def jumpsThrough (bits : Fin J → Bool) (r : ℕ) : ℕ :=
  ∑ j ∈ range (r + 1), if hj : j < J then (bits ⟨j, hj⟩).toNat else 0

/-- The member of the family indexed by `J` binary choices. From `start I` onwards the
size is `height` plus `delta` times the cumulative number of increases. The inherited
`PiecewiseHistory.sizeFn` uses left-closed intervals, with no finite end for the last. -/
def history (F : BottleneckFamily I J) (bits : Fin J → Bool) : PiecewiseHistory (I + J) where
  size j := if j < I then F.recentSize j else F.height + jumpsThrough bits (j - I) * F.delta
  start := F.start
  start_zero := F.start_zero
  start_lt := F.start_lt
  size_pos j _ := by
    split_ifs with h
    · exact F.size_pos j h
    · have hI := F.recent_pos
      have hh := (F.size_pos (I - 1) (by omega)).trans F.above
      exact add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg _) F.delta_pos.le)

/-- On the coalescent clock the common bottleneck contributes exactly `duration / epsilon`
to the cumulative rate, regardless of any older jumps. -/
theorem bottleneckClock (F : BottleneckFamily I J) (bits : Fin J → Bool) :
    cumRate (F.history bits).sizeFn (F.start I) =
      cumRate (F.history bits).sizeFn (F.start (I - 1)) + F.duration / F.epsilon := by
  have hI := F.recent_pos
  have hJ := F.older_pos
  have he : I - 1 + 1 = I := by omega
  have ht := F.start_lt (I - 1) (by omega)
  rw [he] at ht
  have h := ((F.history bits).cumRate_piece (I - 1) (by omega) (F.start I) ht.le
    (fun _ => by simp [history, he])).2
  simpa only [history, ite_eq_left (show I - 1 < I by omega), duration, epsilon] using h

/-- Conditional on no coalescence before the bottleneck, the `m`-lineage first-wait
survival across it is exactly `exp(-C(m,2) duration/epsilon)`: this is a ratio of survival
probabilities, not the unconditional survival from the present. -/
theorem survival_ratio (F : BottleneckFamily I J) (bits : Fin J → Bool) (m : ℕ) :
    Real.exp (-(m.choose 2 : ℝ) * cumRate (F.history bits).sizeFn (F.start I)) /
      Real.exp (-(m.choose 2 : ℝ) * cumRate (F.history bits).sizeFn (F.start (I - 1))) =
      Real.exp (-(m.choose 2 : ℝ) * F.duration / F.epsilon) := by
  rw [← Real.exp_sub, F.bottleneckClock]
  congr 1
  ring

/-- Every bit affects the physical size history: different jump strings are not duplicate
parametrizations, even when two neighboring epoch sizes coincide. -/
theorem history_injective (F : BottleneckFamily I J) :
    Function.Injective (fun bits => (F.history bits).sizeFn) := by
  intro x y hxy
  have counts (r : ℕ) (hr : r < J) : jumpsThrough x r = jumpsThrough y r := by
    have hx (b : Fin J → Bool) := (F.history b).sizeFn_eq (j := I + r) (s := F.start (I + r))
      (by omega) le_rfl (fun h => F.start_lt _ h)
    have e : (F.history x).sizeFn (F.start (I + r)) = (F.history y).sizeFn (F.start (I + r)) :=
      congrFun hxy _
    rw [hx x, hx y] at e
    simp only [history, ite_eq_right (show ¬ I + r < I by omega), Nat.add_sub_cancel_left,
      add_right_inj, mul_left_inj' F.delta_pos.ne', Nat.cast_inj] at e
    exact e
  have inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
    cases a <;> cases b <;> simp_all
  funext ⟨j, hj⟩
  apply inj
  cases j with
  | zero => simpa [jumpsThrough, hj] using counts 0 hj
  | succ r =>
    have step (b : Fin J → Bool) : jumpsThrough b (r + 1) =
        jumpsThrough b r + (b ⟨r + 1, hj⟩).toNat := by
      unfold jumpsThrough
      rw [sum_range_succ, dite_eq_left hj]
    have h := counts (r + 1) hj
    rw [step x, step y, counts r (by omega)] at h
    exact Nat.add_left_cancel h

/-- The set of physical size functions in the family has exactly `2 ^ J` elements. -/
theorem card_range_sizeFn (F : BottleneckFamily I J) :
    Nat.card (Set.range (fun bits => (F.history bits).sizeFn)) = 2 ^ J := by
  rw [Nat.card_congr (Equiv.ofInjective _ F.history_injective).symm, Nat.card_eq_fintype_card]
  simp

private theorem rate_at_shared_start (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {j : ℕ} (hj : j ≤ I) : cumRate (F.history x).sizeFn (F.start j) =
      cumRate (F.history y).sizeFn (F.start j) := by
  induction j with
  | zero => simp [F.start_zero, cumRate]
  | succ j ih =>
    have hJ := F.older_pos
    have hjI : j < I := by omega
    have step (b : Fin J → Bool) : cumRate (F.history b).sizeFn (F.start (j + 1)) =
        cumRate (F.history b).sizeFn (F.start j) +
          (F.start (j + 1) - F.start j) / F.recentSize j := by
      have hs : (F.history b).size j = F.recentSize j := by simp [history, hjI]
      rw [← hs]
      exact ((F.history b).cumRate_piece j (by omega) _ (F.start_lt j (by omega)).le
        (fun _ => le_rfl)).2
    rw [step x, step y, ih (by omega)]

private theorem jumps_step (F : BottleneckFamily I J) (x : Fin J → Bool) {r : ℕ} (hr : r + 1 < J) :
    (F.history x).size (I + (r + 1)) - (F.history x).size (I + r) =
      if x ⟨r + 1, hr⟩ then F.delta else 0 := by
  have step : jumpsThrough x (r + 1) = jumpsThrough x r + (x ⟨r + 1, hr⟩).toNat := by
    unfold jumpsThrough
    rw [sum_range_succ, dite_eq_left hr]
  simp only [history, ite_eq_right (show ¬ I + (r + 1) < I by omega),
    ite_eq_right (show ¬ I + r < I by omega), Nat.add_sub_cancel_left, step, Nat.cast_add]
  cases x ⟨r + 1, hr⟩ <;> simp
  ring

/-- Lemma 2 of Terhorst and Song. For any two choices of older jumps the absolute difference
of the first-coalescence means is at most `J δ exp(-a_m τ_B/ε) / a_m`, `a_m = C(m,2)`.
The common prefix cancels; no ordering of the two histories is needed. -/
theorem abs_firstCoalMean_sub_le (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {m : ℕ} (hm : 2 ≤ m) :
    |firstCoalMean (F.history x).sizeFn m - firstCoalMean (F.history y).sizeFn m| ≤
      J * (F.delta / (m.choose 2 : ℝ)) * Real.exp (-(m.choose 2 : ℝ) * F.duration / F.epsilon) := by
  have hI := F.recent_pos
  have hJ := F.older_pos
  let a : ℝ := (m.choose 2 : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos hm)
  let E (b : Fin J → Bool) (j : ℕ) := Real.exp (-a * cumRate (F.history b).sizeFn (F.start j))
  let U := Real.exp (-a * F.duration / F.epsilon)
  let term (b : Fin J → Bool) (j : ℕ) :=
    ((F.history b).size j - (F.history b).size (j - 1)) * E b j
  have eb {j : ℕ} (hj : I ≤ j) (hk : j < I + J) (b : Fin J → Bool) : E b j ≤ U := by
    let p := F.history b
    have mono := p.cumRate_strictMonoOn (by omega : 0 < I + J)
    have h0 : 0 ≤ cumRate p.sizeFn (F.start (I - 1)) := by
      have h := mono.monotoneOn (a := 0) (b := F.start (I - 1)) (by simp)
        (p.start_nonneg (by omega : I - 1 < I + J)) (p.start_nonneg (by omega))
      simpa [cumRate] using h
    have hcomp : cumRate p.sizeFn (F.start I) ≤ cumRate p.sizeFn (F.start j) :=
      mono.monotoneOn (p.start_nonneg (by omega : I < I + J)) (p.start_nonneg hk)
        (p.start_mono hj hk)
    have hR : F.duration / F.epsilon ≤ cumRate p.sizeFn (F.start j) := by
      apply le_trans _ hcomp
      rw [show cumRate p.sizeFn (F.start I) = _ from F.bottleneckClock b]
      exact le_add_of_nonneg_left h0
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr ha.le)
  have shared {j : ℕ} (hj : j < I) : term x j = term y j := by
    simp only [term, E, F.rate_at_shared_start x y hj.le]
    simp only [history, ite_eq_left hj, ite_eq_left (show j - 1 < I by omega)]
  have diff : a * (firstCoalMean (F.history x).sizeFn m - firstCoalMean (F.history y).sizeFn m) =
      ∑ j ∈ Ico I (I + J), (term x j - term y j) := by
    have closed (b : Fin J → Bool) : a * firstCoalMean (F.history b).sizeFn m =
        F.recentSize 0 + ∑ j ∈ Ico 1 (I + J), term b j := by
      simpa only [a, term, E, history, ite_eq_left hI] using
        (F.history b).choose_two_mul_firstCoalMean (by omega) hm
    rw [mul_sub, closed x, closed y, add_sub_add_left_eq_sub, ← sum_sub_distrib,
      ← sum_Ico_consecutive _ hI (by omega : I ≤ I + J)]
    rw [sum_eq_zero (fun j hj => sub_eq_zero.mpr (shared (mem_Ico.mp hj).2)), zero_add]
  have each (j : ℕ) (hmem : j ∈ Ico I (I + J)) : |term x j - term y j| ≤ F.delta * U := by
    obtain ⟨hij, hjk⟩ := mem_Ico.mp hmem
    have bound (b : Fin J → Bool) : 0 ≤ E b j ∧ E b j ≤ U :=
      ⟨(Real.exp_pos _).le, eb hij hjk b⟩
    have nonnegBound : 0 ≤ F.delta * U := mul_nonneg F.delta_pos.le (Real.exp_pos _).le
    by_cases he : j = I
    · subst j
      have eqE : E x I = E y I := by simp only [E, F.rate_at_shared_start x y le_rfl]
      have start (b : Fin J → Bool) : (F.history b).size I =
          F.height + (b ⟨0, hJ⟩).toNat * F.delta := by simp [history, jumpsThrough, hJ]
      have recent (b : Fin J → Bool) : (F.history b).size (I - 1) = F.epsilon := by
        simp [history, epsilon, show I - 1 < I by omega]
      simp only [term, start, recent, eqE, ← sub_mul, sub_sub_sub_cancel_right,
        add_sub_add_left_eq_sub, ← sub_mul]
      have hy := bound y
      have small := mul_le_mul_of_nonneg_left hy.2 F.delta_pos.le
      cases x ⟨0, hJ⟩ <;> cases y ⟨0, hJ⟩ <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, sub_self,
          sub_zero, zero_sub, neg_mul, zero_mul, one_mul, abs_neg, abs_zero, abs_mul,
          abs_of_nonneg F.delta_pos.le, abs_of_nonneg hy.1] <;> assumption
    · obtain ⟨r, rfl⟩ : ∃ r, j = I + (r + 1) := ⟨j - I - 1, by omega⟩
      have hr : r + 1 < J := by omega
      have bounds (b : Fin J → Bool) : 0 ≤ term b (I + (r + 1)) ∧
          term b (I + (r + 1)) ≤ F.delta * U := by
        have he := bound b
        simp only [term, show I + (r + 1) - 1 = I + r by omega, F.jumps_step b hr]
        cases b ⟨r + 1, hr⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, le_refl,
          true_and] <;> first | exact nonnegBound |
          exact ⟨mul_nonneg F.delta_pos.le he.1, mul_le_mul_of_nonneg_left he.2 F.delta_pos.le⟩
      exact abs_le.mpr ⟨by linarith [(bounds x).1, (bounds y).2],
        by linarith [(bounds x).2, (bounds y).1]⟩
  have h := calc
    |∑ j ∈ Ico I (I + J), (term x j - term y j)| ≤
        ∑ j ∈ Ico I (I + J), |term x j - term y j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Ico I (I + J), F.delta * U := sum_le_sum each
    _ = J * (F.delta * U) := by simp
  rw [← diff, abs_mul, abs_of_pos ha] at h
  change _ ≤ J * (F.delta / a) * U
  rw [show (J : ℝ) * (F.delta / a) * U = J * (F.delta * U) / a by ring]
  exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])

end BottleneckFamily

end Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
