/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Prescribing term lengths and remainder lengths of a series

Let the term lengths be nonnegative with finite sum $S$. In a real normed space of dimension
at least two, a vector $z$ is a possible sum exactly when its norm is at most $S$ and each
doubled term length is at most $S+\|z\|$. For such a target one series maximizes every
remainder norm at once. More generally one can prescribe the entire sequence of remainder
lengths: the initial length, the limit zero and the triangle inequalities between successive
lengths are all that is needed. The complex plane is one example; completeness is not required.
-/

public section

open Filter Finset Set
open scoped Topology

namespace MathlibExt.PrescribedLengths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma step (hd : 1 < Module.rank ℝ E) (z : E) {q a : ℝ} (hq : 0 ≤ q)
    (hlo : |‖z‖ - q| ≤ a) (hhi : a ≤ ‖z‖ + q) : ∃ y : E, ‖y‖ = q ∧ ‖z - y‖ = a := by
  have hs := isConnected_sphere hd (0 : E) hq
  by_cases hz : z = 0
  · obtain ⟨y, hy⟩ := hs.nonempty; have hy' := mem_sphere_zero_iff_norm.mp hy
    subst z; simp only [norm_zero, zero_sub, abs_neg, abs_of_nonneg hq, zero_add] at hlo hhi
    exact ⟨y, hy', by simp [hy', le_antisymm hlo hhi]⟩
  let u : E := (‖z‖⁻¹ : ℝ) • z
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
  have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
  have hv (t : ℝ) : ‖t • u‖ = |t| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  have distv (t : ℝ) : ‖z - t • u‖ = |‖z‖ - t| := by
    calc ‖z - t • u‖ = ‖‖z‖ • u - t • u‖ := by rw [hzu]
         _ = _ := by rw [← sub_smul, hv]
  have plus : q • u ∈ Metric.sphere (0 : E) q := mem_sphere_zero_iff_norm.mpr (by
    rw [hv, abs_of_nonneg hq])
  have minus : (-q) • u ∈ Metric.sphere (0 : E) q := mem_sphere_zero_iff_norm.mpr (by
    rw [hv, abs_neg, abs_of_nonneg hq])
  have I := hs.isPreconnected.intermediate_value plus minus
    (f := fun y : E ↦ ‖z - y‖) (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨y, hy, he⟩ := I (show a ∈ Icc ‖z - q • u‖ ‖z - (-q) • u‖ from by
    rw [distv, distv, sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + q)]
    exact ⟨hlo, hhi⟩)
  exact ⟨y, mem_sphere_zero_iff_norm.mp hy, he⟩

/-- **Exactly which remainder lengths can be prescribed along an entire series?**
In a real normed space of dimension at least two, fix a vector $z$ and summable real term
lengths $a_n$. There is a series with those lengths, sum $z$ and remainder norms $r_n$ after
$n$ terms exactly when $r_0=\|z\|$, $r_n\to0$ and $|r_n-r_{n+1}|\le a_n\le r_n+r_{n+1}$
for every $n$. These inequalities already force nonnegative lengths.

Source: proved here. -/
theorem remainder_lengths_iff (hd : 1 < Module.rank ℝ E) {a r : ℕ → ℝ} (ha : Summable a) (z : E) :
    (∃ u : ℕ → E, HasSum u z ∧ (∀ n, ‖u n‖ = a n) ∧
      ∀ n, ‖z - ∑ i ∈ range n, u i‖ = r n) ↔ r 0 = ‖z‖ ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, |r n - r (n + 1)| ≤ a n ∧ a n ≤ r n + r (n + 1) := by
  constructor
  · rintro ⟨u, hs, hu, hr⟩
    let e n := z - ∑ i ∈ range n, u i
    have hlim : Tendsto e atTop (𝓝 0) := by
      simpa [e] using (tendsto_const_nhds (x := z)).sub hs.tendsto_sum_nat
    refine ⟨by simpa using (hr 0).symm, ?_, fun n ↦ ?_⟩
    · simpa only [show (fun n ↦ ‖e n‖) = r from funext hr] using
        tendsto_zero_iff_norm_tendsto_zero.mp hlim
    · have eq : e n - e (n + 1) = u n := by simp [e, sum_range_succ]
      rw [← hu, ← hr, ← hr]; change |‖e n‖ - ‖e (n + 1)‖| ≤ _ ∧ _ ≤ ‖e n‖ + ‖e (n + 1)‖
      rw [← eq]; exact ⟨abs_norm_sub_norm_le .., norm_sub_le ..⟩
  · rintro ⟨h0, hlim, htri⟩
    have H n (x : {x : E // ‖x‖ = r n}) :
        ∃ y : {y : E // ‖y‖ = r (n + 1)}, ‖x.val - y.val‖ = a n := by
      obtain ⟨hl, hh⟩ := htri n
      have hn : 0 ≤ r (n + 1) := by linarith [(abs_le.mp hl).2]
      obtain ⟨y, hy, hxy⟩ := step hd x.val (a := a n) hn
        (by rwa [x.2]) (by rwa [x.2])
      exact ⟨⟨y, hy⟩, hxy⟩
    let x (n : ℕ) : {y : E // ‖y‖ = r n} := Nat.rec (motive := fun k ↦ {y : E // ‖y‖ = r k})
      ⟨z, h0.symm⟩ (fun k y ↦ (H k y).choose) n
    let e n := (x n).val
    let u n := e n - e (n + 1)
    have hu n : ‖u n‖ = a n := (H n (x n)).choose_spec
    have he : Tendsto e atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [show (fun n ↦ ‖e n‖) = r from funext fun n ↦ (x n).2] using hlim)
    have ps n : ∑ i ∈ range n, u i = z - e n := sum_range_sub' e n
    refine ⟨u, (hasSum_iff_tendsto_nat_of_summable_norm (by simpa only [hu] using ha)).mpr ?_,
      hu, fun n ↦ ?_⟩
    · simpa only [ps, sub_zero] using (tendsto_const_nhds (x := z)).sub he
    · rw [ps, sub_sub_cancel]; exact (x n).2

private lemma sharp_witness (hd : 1 < Module.rank ℝ E) {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ n, 0 ≤ a n) {z : E} (outer : ‖z‖ ≤ ∑' i, a i)
    (inner : ∀ i, 2 * a i ≤ (∑' k, a k) + ‖z‖) :
    ∃ u : ℕ → E, HasSum u z ∧ (∀ i, ‖u i‖ = a i) ∧ ∀ n, ‖z - ∑ i ∈ range n, u i‖ =
      min (∑' k, a (k + n)) (‖z‖ + ∑ i ∈ range n, a i) := by
  let p n := ∑ i ∈ range n, a i
  let t n := ∑' k, a (k + n)
  have total n : p n + t n = ∑' i, a i := ha.sum_add_tsum_nat_add n
  have hpn n : 0 ≤ p n := sum_nonneg fun i _ ↦ hn i
  have htn n : 0 ≤ t n := tsum_nonneg fun k ↦ hn (k+n)
  have ps n : p (n + 1) = p n + a n := sum_range_succ _ _
  apply (remainder_lengths_iff hd ha z).mpr
  refine ⟨by simpa [t, p] using min_eq_right outer, ?_, fun n ↦ ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sum_nat_add a)
    · exact fun n ↦ le_min (htn n) (add_nonneg (norm_nonneg _) (hpn n))
    · exact fun n ↦ min_le_left ..
  · change |min (t n) (‖z‖ + p n) - min (t (n + 1)) (‖z‖ + p (n + 1))| ≤ a n ∧ _
    change _ ∧ a n ≤ min (t n) (‖z‖ + p n) + min (t (n + 1)) (‖z‖ + p (n + 1))
    have ht : t (n + 1) = t n - a n := by linarith [total n, total (n + 1), ps n]
    have hbal := inner n
    have htail : 0 ≤ t n - a n := ht ▸ htn (n + 1)
    have hb := total n
    have hpos := hn n
    have hp := hpn n
    have hz := norm_nonneg z
    rw [ps, ht, abs_le]; simp only [min_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- **An annulus is the set of all sums with prescribed term lengths.**
Let $a_n\ge0$ be summable with total $S$. In any real normed space of dimension at least two,
a vector $z$ is the sum of a series with term lengths $a_n$ precisely when $\|z\|\le S$ and
$2a_n\le S+\|z\|$ for every index. In particular the attainable norms have no gaps, including
when some or all of the lengths vanish.

Source: proved here. -/
theorem attainable_iff (hd : 1 < Module.rank ℝ E) {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ n, 0 ≤ a n) (z : E) :
    (∃ u : ℕ → E, HasSum u z ∧ ∀ n, ‖u n‖ = a n) ↔
      ‖z‖ ≤ ∑' i, a i ∧ ∀ n, 2 * a n ≤ (∑' i, a i) + ‖z‖ := by
  constructor
  · rintro ⟨u, hs, hu⟩; refine ⟨hs.norm_le_of_bounded ha.hasSum (fun i ↦ (hu i).le), fun n ↦ ?_⟩
    have H := hs.sub (hasSum_ite_eq n (u n))
    have K := ha.hasSum.sub (hasSum_ite_eq n (a n))
    have h := H.norm_le_of_bounded K (fun i ↦ by by_cases e : i = n <;> simp [e, hu])
    rw [norm_sub_rev] at h; linarith [norm_sub_norm_le (u n) z, hu n]
  · rintro ⟨ho, hi⟩; obtain ⟨u, hs, hu, _⟩ := sharp_witness hd ha hn ho hi
    exact ⟨u, hs, hu⟩

/-- **One series simultaneously maximizes the errors at every truncation.**
In a real normed space of dimension at least two, fix summable nonnegative lengths of total
$S$ and a target $z$ satisfying $\|z\|\le S$ and $2a_i\le S+\|z\|$ for every $i$. Among
series with these lengths and sum $z$, the pointwise greatest remainder-norm sequence is
$\min(S-P_n,\|z\|+P_n)$, where $P_n$ is the sum of the first $n$ lengths. The same series
attains all entries, not just one prescribed truncation.

Source: proved here. -/
theorem greatest_remainders (hd : 1 < Module.rank ℝ E) {a : ℕ → ℝ} (ha : Summable a)
    (hn : ∀ n, 0 ≤ a n) {z : E} (outer : ‖z‖ ≤ ∑' i, a i)
    (inner : ∀ i, 2 * a i ≤ (∑' k, a k) + ‖z‖) :
    IsGreatest {r : ℕ → ℝ | ∃ u : ℕ → E, HasSum u z ∧ (∀ i, ‖u i‖ = a i) ∧
      ∀ n, ‖z - ∑ i ∈ range n, u i‖ = r n}
      (fun n ↦ min (∑' k, a (k + n)) (‖z‖ + ∑ i ∈ range n, a i)) := by
  refine ⟨sharp_witness hd ha hn outer inner, ?_⟩
  rintro r ⟨u, hs, hu, hr⟩ n; rw [← hr]; apply le_min
  · exact ((hasSum_nat_add_iff' n).mpr hs).norm_le_of_bounded
      (((summable_nat_add_iff n).mpr ha).hasSum) fun i ↦ (hu _).le
  · exact (norm_sub_le ..).trans (add_le_add_right (norm_sum_le_of_le _ fun i _ ↦ (hu i).le) _)

end MathlibExt.PrescribedLengths
