/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.DarbouxIntegral
public import MathlibExt.Analysis.StieltjesRSIntegral
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Detecting partition refinement with lower Darboux sums

A single nondecreasing ramp of slope at most one separates any two partitions when the proposed
refinement misses a point. For uniform partitions the resulting order is divisibility.
-/

public section

open Set Finset

namespace MathlibExt.Analysis.Integration

variable {a b : ℝ}

private lemma lower_mono_left {f : ℝ → ℝ} (hf : Monotone f) (P : Partition a b) :
    lowerDarbouxSum f P = ∑ i : Fin P.n,
      f (P.points i.castSucc) * (P.points i.succ - P.points i.castSucc) := by
  unfold lowerDarbouxSum
  apply sum_congr rfl; intro i _
  have h := P.ordered.monotone (Fin.castSucc_lt_succ (i := i)).le
  have hmin : IsLeast (f '' Icc (P.points i.castSucc) (P.points i.succ))
      (f (P.points i.castSucc)) :=
    ⟨⟨_, left_mem_Icc.mpr h, rfl⟩, fun _ ⟨_, hx, he⟩ => he ▸ hf hx.1⟩
  rw [hmin.csInf_eq]

-- The cells to the right of an actual partition point add up to its distance from b.
private lemma tail_width (P : Partition a b) (j : Fin (P.n + 1)) :
    (∑ i : Fin P.n, if j ≤ i.castSucc then P.points i.succ - P.points i.castSucc else 0) =
      b - P.points j := by
  let H (k : Fin (P.n + 1)) := if j ≤ k then P.points k - P.points j else 0
  have hstep (i : Fin P.n) : (if j ≤ i.castSucc then P.points i.succ - P.points i.castSucc else 0)
      = H i.succ - H i.castSucc := by
    by_cases h : j ≤ i.castSucc
    · simp [H, h, h.trans Fin.castSucc_lt_succ.le]
    · by_cases e : j = i.succ
      · simp [H, e]
      · have h' : ¬ j ≤ i.succ := fun he => h (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne he e))
        simp [H, h, h']
  simp_rw [hstep]; rw [sum_sub_distrib]
  have he : H 0 = 0 := by by_cases h : j ≤ 0 <;> simp [H, h, Fin.le_zero_iff.mp] at *
  have ht : H (Fin.last P.n) = b - P.points j := by simp [H, Fin.le_last, P.last]
  linarith [Fin.sum_univ_succ H, Fin.sum_univ_castSucc H]

private noncomputable def ramp (u c x : ℝ) := min (max (x - u) 0) (c - u)

private lemma monotone_ramp (u c : ℝ) : Monotone (ramp u c) := fun _ _ h =>
  min_le_min (max_le_max (sub_le_sub_right h _) le_rfl) le_rfl

private lemma lipschitz_ramp (u c : ℝ) : LipschitzWith 1 (ramp u c) := by
  have ht : LipschitzWith 1 (fun x : ℝ => x - u) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y; simp [Real.dist_eq, sub_sub_sub_cancel_right]
  have hm : LipschitzWith 1 (fun x : ℝ => max (x - u) 0) := by
    simpa [Function.comp_def] using lipschitzWith_max.comp (ht.prodMk (LipschitzWith.const (0 : ℝ)))
  change LipschitzWith 1 (fun x : ℝ => min (max (x - u) 0) (c - u))
  simpa [Function.comp_def] using
    lipschitzWith_min.comp (hm.prodMk (LipschitzWith.const (c - u)))

private lemma missed_point {P Q : Partition a b} (j : Fin (P.n + 1))
    (hmiss : P.points j ∉ Q.pointSet) :
    ∃ f : ℝ → ℝ, Monotone f ∧ LipschitzWith 1 f ∧ lowerDarbouxSum f Q < lowerDarbouxSum f P := by
  classical
  let c := P.points j
  have hn (i : Fin (Q.n + 1)) : Q.points i ≠ c := fun e => hmiss ⟨i, e⟩
  have ha : a ≤ c := P.first ▸ P.ordered.monotone (Fin.zero_le j)
  have hb : c ≤ b := P.last ▸ P.ordered.monotone (Fin.le_last j)
  let left := univ.filter (fun i => Q.points i ≤ c)
  let right := univ.filter (fun i => c ≤ Q.points i)
  have hleft : left.Nonempty := ⟨0, by simpa [left, Q.first] using ha⟩
  have hright : right.Nonempty := ⟨Fin.last _, by simpa [right, Q.last] using hb⟩
  obtain ⟨l, hl, hmax⟩ := left.exists_max_image Q.points hleft
  obtain ⟨k, hk, hmin⟩ := right.exists_min_image Q.points hright
  let u := Q.points l
  have hu : u < c := lt_of_le_of_ne (mem_filter.mp hl).2 (hn l)
  have hv : c < Q.points k := lt_of_le_of_ne (mem_filter.mp hk).2 (hn k).symm
  let f := ramp u c
  have hm : Monotone f := monotone_ramp u c
  have hflat (x : ℝ) (hx : c ≤ x) : f x = c - u := by
    change min (max (x - u) 0) (c - u) = _
    exact min_eq_right ((sub_le_sub_right hx u).trans (le_max_left _ _))
  have hP : (c - u) * (b - c) ≤ lowerDarbouxSum f P := by
    rw [lower_mono_left hm, ← tail_width P j, mul_sum]
    apply sum_le_sum; intro i _
    split_ifs with h
    · rw [hflat _ (P.ordered.monotone h)]
    · rw [mul_zero]; exact mul_nonneg (le_min (le_max_right _ _) (sub_nonneg.mpr hu.le))
        (P.succ_sub_castSucc_nonneg i)
  have hQ : lowerDarbouxSum f Q = (c - u) * (b - Q.points k) := by
    rw [lower_mono_left hm, ← tail_width Q k, mul_sum]
    apply sum_congr rfl; intro i _
    split_ifs with h
    · rw [hflat _ (hv.le.trans (Q.ordered.monotone h))]
    · have hx : Q.points i.castSucc ≤ u := by
        apply hmax; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        by_contra! hlt
        exact h (Q.ordered.le_iff_le.mp (hmin _ (mem_filter.mpr ⟨mem_univ _, hlt.le⟩)))
      simp [f, ramp, max_eq_right (sub_nonpos.mpr hx), min_eq_left (sub_nonneg.mpr hu.le)]
  refine ⟨f, hm, lipschitz_ramp _ _, ?_⟩
  rw [hQ]; exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hv b) (sub_pos.mpr hu)).trans_le hP

/-- **Nondecreasing 1-Lipschitz tests detect refinement of partitions.** Let $P,Q$ be finite
partitions of a real interval $[a,b]$. Every point of $P$ belongs to $Q$ exactly when the lower
Darboux sum on $P$ is at most the lower sum on $Q$ for every nondecreasing 1-Lipschitz function.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.1,
Proposition 5.1.7, p. 183, gives the forward inequality for bounded functions. Exercise 5.1.10,
p. 189, asks about monotonicity along uniform partitions. The converse for arbitrary partitions
using only nondecreasing 1-Lipschitz tests is derived here. -/
theorem Partition.isRefinement_iff_lowerDarbouxSum_mono {P Q : Partition a b} :
    Q.IsRefinement P ↔ ∀ f : ℝ → ℝ, Monotone f → LipschitzWith 1 f →
      lowerDarbouxSum f P ≤ lowerDarbouxSum f Q := by
  constructor
  · intro h f _ hf
    exact (lowerDarbouxSum_le_and_upperDarbouxSum_le_of_isRefinement
      (isCompact_Icc.bddBelow_image hf.continuous.continuousOn)
      (isCompact_Icc.bddAbove_image hf.continuous.continuousOn) h).1
  · intro h x hx
    obtain ⟨j, rfl⟩ := hx
    by_contra hmiss
    obtain ⟨f, hm, hL, hn⟩ := missed_point j hmiss
    exact hn.not_ge (h f hm hL)

private lemma uniform_refines_iff (hab : a < b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Partition.uniform hab n hn).IsRefinement (Partition.uniform hab m hm) ↔ m ∣ n := by
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro h
    let i : Fin (m + 1) := ⟨1, by omega⟩
    obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
    change a + (j.val : ℝ) * ((b - a) / n) = a + (i.val : ℝ) * ((b - a) / m) at hj
    have he := add_left_cancel hj
    simp only [i, Nat.cast_one, one_mul] at he
    field_simp at he
    refine ⟨j.val, ?_⟩
    exact_mod_cast (show (n : ℝ) = m * j.val by simpa only [mul_comm] using he.symm)
  · rintro ⟨k, hk⟩ x ⟨i, rfl⟩
    let j : Fin (n + 1) := ⟨i.val * k, by
      have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      exact Nat.lt_succ_of_le (hk ▸ Nat.mul_le_mul_right k hi)⟩
    refine ⟨j, ?_⟩
    change a + ((i.val * k : ℕ) : ℝ) * ((b - a) / n) = a + (i.val : ℝ) * ((b - a) / m)
    congr 1
    have hk' : (n : ℝ) = m * k := by exact_mod_cast hk
    push_cast; field_simp; rw [hk']; ring

/-- **Divisibility orders uniform-grid lower sums.** Let $a<b$ and let $m,n$ be positive
integers. The lower Darboux sum on the uniform $m$-cell partition of $[a,b]$ is at most that
on the uniform $n$-cell partition for every nondecreasing 1-Lipschitz real function exactly when
$m$ divides $n$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.1, Exercise 5.1.10, p. 189, asks whether the sequence of lower sums on uniform
partitions of $[0,1]$ is always monotone for bounded functions. The divisibility criterion and
the restricted class of test functions are derived here. -/
theorem lowerDarbouxSum_uniform_le_iff_dvd (hab : a < b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ f : ℝ → ℝ, Monotone f → LipschitzWith 1 f →
      lowerDarbouxSum f (Partition.uniform hab m hm) ≤
        lowerDarbouxSum f (Partition.uniform hab n hn)) ↔ m ∣ n :=
  Partition.isRefinement_iff_lowerDarbouxSum_mono.symm.trans (uniform_refines_iff hab hm hn)

end MathlibExt.Analysis.Integration
