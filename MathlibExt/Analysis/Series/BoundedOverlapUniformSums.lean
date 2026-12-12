/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Uniform sums of pointwise sparse families

A common bound on the number of nonzero summands at a point makes uniform smallness of the
individual terms control every unordered tail. Finiteness without a common bound does not:
rows of increasing length can each carry unit mass while every entry becomes small.
-/

public section

open Filter Set
open scoped Topology

namespace MathlibExt.FunctionSeries

/-- **For bounded overlap, uniform summability is equivalent to uniform decay of the terms.**
Let $f_i$ be functions from a set to a normed abelian group. Suppose there is a natural number
$d$ such that at each point at most $d$ functions are nonzero. The net of finite partial sums
then converges uniformly to the pointwise sum exactly when, for each $\varepsilon>0$, all but
finitely many indices satisfy $\|f_i(x)\|<\varepsilon$ at every point $x$. Neither completeness
of the group nor countability of the index set is required.

Source: proved here. For a particular family of disjoint bumps see Jiří Lebl,
*Basic Analysis II*, v6.3, §11.2, Exercise 11.2.8, p. 152, https://www.jirka.org/ra/.
The bounded-overlap characterization is a separate result. -/
theorem hasSumUniformly_iff_terms_of_bounded_overlap {ι X E : Type*} [NormedAddCommGroup E]
    {f : ι → X → E} {d : ℕ} (h : ∀ x, ∃ T : Finset ι, T.card ≤ d ∧ ∀ i ∉ T, f i x = 0) :
    HasSumUniformly f (fun x ↦ ∑' i, f i x) ↔ TendstoUniformly f (fun _ ↦ 0) cofinite := by
  classical
  constructor
  · intro hu
    have hh : Summable (UniformFun.ofFun ∘ f) := hu.summableUniformly
    exact UniformFun.tendsto_iff_tendstoUniformly.mp hh.tendsto_cofinite_zero
  · intro hu
    refine hasSumUniformly_iff_tendstoUniformly.mpr <| Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    let δ := ε / ((d : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨B, hB, hsmall⟩ := hasBasis_cofinite.eventually_iff.mp
      ((Metric.tendstoUniformly_iff.mp hu) δ hδ)
    filter_upwards [eventually_ge_atTop hB.toFinset] with F hF
    intro x
    obtain ⟨T, hT, hzero⟩ := h x
    have hsum : ∑ i ∈ T ∩ F, f i x = ∑ i ∈ F, f i x := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro i hi hn; exact hzero i (fun h ↦ hn (Finset.mem_inter.mpr ⟨h, hi⟩))
    have hdiff : (∑' i, f i x) - (∑ i ∈ F, f i x) = ∑ i ∈ T \ (T ∩ F), f i x := by
      rw [tsum_eq_sum hzero, ← hsum, Finset.sum_sdiff_eq_sub Finset.inter_subset_left]
    rw [dist_eq_norm, hdiff]
    let A := T \ (T ∩ F)
    have hcard : A.card ≤ d := (Finset.card_le_card Finset.sdiff_subset).trans hT
    have bound (i) (hi : i ∈ A) : ‖f i x‖ ≤ δ := by
      obtain ⟨hit, hiTF⟩ := Finset.mem_sdiff.mp hi
      have hnot : i ∉ B := fun hb ↦ hiTF (Finset.mem_inter.mpr ⟨hit, hF (hB.mem_toFinset.mpr hb)⟩)
      simpa using (hsmall hnot x).le
    have hc : (A.card : ℝ) ≤ d := by exact_mod_cast hcard
    have hd : δ * ((d : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
    calc ‖∑ i ∈ A, f i x‖ ≤ ∑ i ∈ A, ‖f i x‖ := norm_sum_le _ _
         _ ≤ A.card • δ := A.sum_le_card_nsmul _ _ bound
         _ ≤ (d : ℝ) * δ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hδ.le
         _ < ε := by linarith

/-- **Pointwise finite overlap alone does not turn uniformly vanishing terms into a uniform sum.**
There is a family $f_n:\mathbb N\to\mathbb R$ of nonnegative terms tending uniformly to zero.
At every argument only finitely many terms are nonzero and their sum is one, yet the series
is not uniformly summable. Row $x$ has $x+1$ equal entries at indices $x$ through $2x$.

Source: proved here. Compare the disjoint-support example in Jiří Lebl, *Basic Analysis II*,
v6.3, §11.2, Exercise 11.2.8, p. 152, https://www.jirka.org/ra/. The unbounded-overlap
construction and its failure of uniform summability are proved here. -/
theorem exists_pointFinite_uniformly_null_not_uniformly_summable :
    ∃ f : ℕ → ℕ → ℝ, (∀ n x, 0 ≤ f n x) ∧ TendstoUniformly f (fun _ ↦ 0) atTop ∧
      (∀ x, (Function.support (fun n ↦ f n x)).Finite ∧ HasSum (fun n ↦ f n x) 1) ∧
      ¬SummableUniformly f := by
  classical
  let T (x : ℕ) := Finset.Ico x (2 * x + 1)
  let f (n x : ℕ) : ℝ := if n ∈ T x then 1 / ((x : ℝ) + 1) else 0
  have hz {x n : ℕ} (hn : n ∉ T x) : f n x = 0 := by simp [f, hn]
  have hsum (x : ℕ) : HasSum (fun n ↦ f n x) 1 := by
    have H : HasSum (fun n ↦ f n x) (∑ n ∈ T x, f n x) :=
      hasSum_sum_of_ne_finset_zero (fun n hn ↦ hz hn)
    have hcard : (T x).card = x + 1 := by simp only [T, Nat.card_Ico]; omega
    have hs : ∑ n ∈ T x, f n x = 1 := by
      simp only [f, Finset.sum_ite_of_true (fun _ h ↦ h), Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; field_simp
    rwa [hs] at H
  refine ⟨f, fun n x ↦ ?_, ?_, fun x ↦ ⟨?_, hsum x⟩, ?_⟩
  · dsimp [f]; split_ifs <;> positivity
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    have H := (Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp H
    filter_upwards [eventually_ge_atTop (2 * M + 1)] with n hn
    intro x
    by_cases hnx : n ∈ T x
    · have hlt := (Finset.mem_Ico.mp hnx).2
      simpa [f, hnx, dist_comm] using hM x (by omega)
    · simpa [hz hnx] using hε
  · apply (T x).finite_toSet.subset
    intro n hn; by_contra h; exact hn (hz h)
  · intro hu
    have H := hu.hasSumUniformly.tendstoUniformly
    obtain ⟨F, hF⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp H) 1 zero_lt_one)
    obtain ⟨x, hx⟩ := F.exists_nat_subset_range
    have small := hF F le_rfl x
    have hs : ∑ n ∈ F, f n x = 0 := Finset.sum_eq_zero fun n hn ↦ hz fun h ↦
      (Finset.mem_range.mp (hx hn)).not_ge (Finset.mem_Ico.mp h).1
    simp [hs, (hsum x).tsum_eq] at small

end MathlibExt.FunctionSeries
