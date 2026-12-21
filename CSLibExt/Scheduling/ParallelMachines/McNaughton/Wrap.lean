/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ParallelMachines.McNaughton.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Construct a wraparound schedule

Concatenate jobs in their supplied order on one long strip. Processor `j` receives
strip `[j*T,(j+1)*T)`, shifted back to time zero. Return the positive intersections
only. A split job starts earlier on the higher-numbered machine; its two local intervals
are disjoint because the job length does not exceed one strip width.
-/

@[expose] public section

namespace Cslib.Scheduling.McNaughton

open Finset StripIntervals
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

/-- **Beginning of a job on the unwrapped strip.** Sum the processing times of the
strictly preceding indices. Equal lengths still refer to distinct jobs.

Source: consecutive alignment of tasks in M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1, Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
def offset (p : Fin n → K) (i : Fin n) : K := ∑ k ∈ Iio i, p k

/-- **Earlier jobs finish before later jobs start on the strip.** Idling and parallel
execution are introduced neither by equal processing times nor by zero-length jobs.

Source: alignment used by M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for
Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3); the inequality is proved here. -/
theorem offset_bounds (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (i : Fin n) :
    0 ≤ offset p i ∧ offset p i + p i ≤ ∑ k, p k ∧ ∀ j, i < j → offset p i + p i ≤ offset p j := by
  classical
  have fresh : i ∉ Iio i := by simp
  have eq : offset p i + p i = ∑ k ∈ insert i (Iio i), p k := by
    rw [sum_insert fresh, offset, add_comm]
  refine ⟨sum_nonneg (fun _ _ => pos _),eq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => pos _),?_⟩
  intro j lt; rw [eq]; apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pos _)
  exact insert_subset (mem_Iio.mpr lt) (fun _ m => mem_Iio.mpr ((mem_Iio.mp m).trans lt))

/-- **Clipped job-machine interval.** The local endpoints are the job's strip endpoints
clipped to that processor's row. A zero-length result is not an execution piece.

Source: McNaughton's wraparound rule; M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling
for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[§III, Algorithm 1, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3). Reference: R.
McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science 6(1) (1959),
1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
def portion (p : Fin n → K) (T : K) (i : Fin n) (j : Fin m) : Piece n m K :=
  ⟨i,j,clip T (offset p i) j.val,clip T (offset p i + p i) j.val⟩

/-- **Timed pieces produced by wrapping.** For each original job and machine, keep
its positive-length local interval. The rows specify which processor executes each piece;
the output therefore needs no subsequent machine assignment. This does not validate the
width: if a job exceeds `T`, its pieces can run simultaneously on different processors.

Source: R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science 6(1)
(1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified); M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1 and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
def wrap (p : Fin n → K) (m : ℕ) (T : K) : Finset (Piece n m K) :=
  (univ.image (fun ij : Fin n × Fin m => portion p T ij.1 ij.2)).filter (fun s => s.start < s.stop)

omit [IsStrictOrderedRing K] in
private theorem mem_wrap {p : Fin n → K} {T : K} {s : Piece n m K} :
    s ∈ wrap p m T ↔ s.start < s.stop ∧ s = portion p T s.job s.machine := by
  constructor
  · intro mem; obtain ⟨im,live⟩ := mem_filter.mp mem
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp im; exact ⟨live,rfl⟩
  · rintro ⟨live,eq⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(s.job,s.machine),mem_univ _,eq.symm⟩,live⟩

private theorem monotone_clip (T : K) (j : ℕ) : Monotone (fun x => clip T x j) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))

/-- **Going to the next processor wraps back in time.** For a job of length at most
one row width the end of its portion on any later row is at or before its start on the
earlier row. This inequality also holds for clipped portions of zero length.

Source: wraparound of a split task in M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling
for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[Algorithm 1 and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
theorem portion_backwards {p : Fin n → K} {T : K} (h : 0 ≤ T) (bound : ∀ i, p i ≤ T)
    {i : Fin n} {j k : Fin m} (lt : j < k) : (portion p T i k).stop ≤ (portion p T i j).start := by
  have gap : ((j.val:K)+1)*T ≤ (k.val:K)*T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.val + 1 ≤ k.val from lt)) h
  unfold portion clip; dsimp only; apply max_le_max le_rfl
  apply min_le_min le_rfl; linarith [bound i]

private theorem supplied (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (T : K) (nonneg : 0 ≤ T)
    (enough : (∑ i, p i) ≤ (m : K) * T) (i : Fin n) : service (wrap p m T) i = p i := by
  classical
  let f (j : Fin m) := portion p T i j
  let use := univ.filter (fun j : Fin m => (f j).start < (f j).stop)
  have same : (wrap p m T).filter (fun s => s.job = i) = use.image f := by
    ext s; constructor
    · intro hit; obtain ⟨h,job⟩ := mem_filter.mp hit; obtain ⟨pos,eq⟩ := mem_wrap.mp h
      refine mem_image.mpr ⟨s.machine,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [f,← job,← eq] using pos
      · simp only [f,← job,← eq]
    · intro hit; obtain ⟨j,h,rfl⟩ := mem_image.mp hit
      exact mem_filter.mpr ⟨mem_wrap.mpr ⟨(mem_filter.mp h).2,rfl⟩,rfl⟩
  have nonnegDiff (j : Fin m) : (f j).start ≤ (f j).stop :=
    monotone_clip T j (le_add_of_nonneg_right (pos i))
  have full : service (wrap p m T) i = ∑ j, ((f j).stop - (f j).start) := by
    rw [service,same,sum_image (fun a _ b _ eq => congrArg Piece.machine eq)]
    apply sum_subset (filter_subset ..)
    intro j _ no
    have neg : ¬ (f j).start < (f j).stop := fun lt => no (mem_filter.mpr ⟨mem_univ _,lt⟩)
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt neg) (nonnegDiff j))
  obtain ⟨start,within,_⟩ := offset_bounds p pos i
  have clipSum (x : K) (lo : 0 ≤ x) (hi : x ≤ (m : K) * T) :
      (∑ j : Fin m, clip T x j.val) = x := by
    rw [Fin.sum_univ_eq_sum_range (fun j => clip T x j) m]; exact sum_clip m T x nonneg lo hi
  rw [full]; simp only [f,portion,sum_sub_distrib]
  rw [clipSum _ (add_nonneg start (pos i)) (within.trans enough),
    clipSum _ start ((le_add_of_nonneg_right (pos i)).trans (within.trans enough))]; linarith

/-- **Validity at any horizon meeting the two lower bounds.** Every positive piece is
inside the horizon; neither machines nor jobs overlap themselves; the total time supplied
to each job is its original duration. Zero work is represented by no pieces.

Source: McNaughton's wraparound construction in M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3).
Reference: R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science
6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
theorem wrap_valid (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (m : ℕ) (T : K) (h : 0 ≤ T)
    (one : ∀ i, p i ≤ T) (all : (∑ i, p i) ≤ (m : K) * T) : ValidAt p (wrap p m T) T := by
  refine ⟨h,?_,?_,supplied p pos T h all⟩
  · intro s ms; obtain ⟨live,eq⟩ := mem_wrap.mp ms; rw [eq] at live ⊢
    exact ⟨le_max_left ..,live,max_le h (min_le_left ..)⟩
  · intro s ms t mt diff shared
    obtain ⟨_,eq⟩ := mem_wrap.mp ms; obtain ⟨_,eq'⟩ := mem_wrap.mp mt
    rcases shared with machine | job
    · have ne : s.job ≠ t.job := fun hh => diff (eq.trans (by rw [hh,machine,← eq']))
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact Or.inl (by rw [eq,eq',← machine]
                         exact monotone_clip T _ ((offset_bounds p pos _).2.2 _ lt))
      · exact Or.inr (by rw [eq,eq',← machine]
                         exact monotone_clip T _ ((offset_bounds p pos _).2.2 _ gt))
    · have ne : s.machine ≠ t.machine := fun hh => diff (eq.trans (by rw [job,hh,← eq']))
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact Or.inr (by rw [eq,eq',← job]; exact portion_backwards h one lt)
      · exact Or.inl (by rw [eq,eq',← job]; exact portion_backwards h one gt)

end Cslib.Scheduling.McNaughton
