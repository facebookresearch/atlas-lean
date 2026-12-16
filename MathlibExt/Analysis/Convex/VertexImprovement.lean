/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingBasic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Improving a feasible point without introducing new coordinates

For the equality system $Lx=b$ in the nonnegative orthant, a linear objective bounded above
admits a vertex at least as good as a given feasible start on that start's coordinate face.
The vertex is extreme in the original feasible set, not just in a restricted problem.
-/

public section

namespace MathlibExt.Analysis.Convex.LPBasic

open Function Set

variable {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]
variable (L : (ι → ℝ) →ₗ[ℝ] E) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (b : E)

-- Proved here: bounded objective values rule out strictly positive gain on a nonnegative
-- kernel ray, even when the feasible set itself is unbounded.
omit [Finite ι] in
private lemma gain_nonpos_of_ray {x d : ι → ℝ} (hx : 0 ≤ x) (hL : L x = b)
    (hb : BddAbove (c '' {y | 0 ≤ y ∧ L y = b})) (hd : 0 ≤ d) (hker : L d = 0) : c d ≤ 0 := by
  obtain ⟨B, hB⟩ := hb
  have hcx : c x ≤ B := hB ⟨x, ⟨hx, hL⟩, rfl⟩
  by_contra! hp
  let t := (B - c x + 1) / c d
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have hn : 0 ≤ x + t • d := fun i => add_nonneg (hx i) (mul_nonneg ht (hd i))
  have hval : c (x + t • d) ≤ B := hB ⟨x + t • d, ⟨hn, by
    rw [map_add, map_smul, hker, smul_zero, add_zero, hL]⟩, rfl⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hval
  linarith

-- Proved here: a nonbasic feasible point admits a direction of nonnegative gain pointing
-- toward at least one coordinate boundary.
omit [Finite ι] in
private lemma exists_boundary_direction {x : ι → ℝ} (hx : 0 ≤ x) (hL : L x = b)
    (hb : BddAbove (c '' {y | 0 ≤ y ∧ L y = b})) (hn : ¬ IsBasicPt L x) :
    ∃ d : ι → ℝ, L d = 0 ∧ (∀ i, x i = 0 → d i = 0) ∧ 0 ≤ c d ∧ ∃ i, d i < 0 := by
  classical
  simp only [IsBasicPt, not_forall] at hn
  obtain ⟨w, hker, hzero, hw⟩ := hn
  obtain ⟨d, hd, hoff, hd0, hgain⟩ : ∃ d : ι → ℝ,
      L d = 0 ∧ (∀ i, x i = 0 → d i = 0) ∧ d ≠ 0 ∧ 0 ≤ c d := by
    rcases le_total 0 (c w) with hp | hp
    · exact ⟨w, hker, hzero, hw, hp⟩
    · exact ⟨-w, by simp [hker], fun i hi => by simp [hzero i hi], neg_ne_zero.mpr hw, by simpa⟩
  by_cases hneg : ∃ i, d i < 0
  · exact ⟨d, hd, hoff, hgain, hneg⟩
  push Not at hneg
  have hflat := gain_nonpos_of_ray L c b hx hL hb hneg hd
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd0
  exact ⟨-d, by simp [hd], fun i hi => by simp [hoff i hi], by simpa using hflat,
    i, neg_lt_zero.mpr ((hneg i).lt_of_ne hi.symm)⟩

/-- **Improvement by deleting a coordinate.** Let $I$ be finite and $E$ a real vector space.
Let $L:\mathbb R^I\to E$ and $c:\mathbb R^I\to\mathbb R$ be linear. For $b\in E$, write
$F=\{z\in\mathbb R^I : z\ge0,\ Lz=b\}$. Suppose $c$ is bounded above on $F$.
For every nonextreme point $x$ of $F$, some $y\in F$ has $c(y)\ge c(x)$ and support strictly
contained in the support of $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, Appendix A, proof of Lemma A.2.11, p. 340;
proved here with a linear map for the equality constraints. -/
theorem exists_improvement_ssubset_support {x : ι → ℝ} (hx : 0 ≤ x) (hL : L x = b)
    (hb : BddAbove (c '' {y | 0 ≤ y ∧ L y = b}))
    (hn : x ∉ extremePoints ℝ {y | 0 ≤ y ∧ L y = b}) :
    ∃ y : ι → ℝ, 0 ≤ y ∧ L y = b ∧ c x ≤ c y ∧ support y ⊂ support x := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨d, hd, hoff, hgain, j, hj⟩ := exists_boundary_direction L c b hx hL hb
    (fun h => hn ((isBasicPt_iff_mem_extremePoints L b hx hL).mp h))
  let S := Finset.univ.filter fun i => d i < 0
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image (fun i => x i / -d i)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hkneg := (Finset.mem_filter.mp hk).2
  let t := x k / -d k
  have ht : 0 ≤ t := div_nonneg (hx k) (neg_nonneg.mpr hkneg.le)
  have hkill : x k + t * d k = 0 := by
    have hdiv : t * -d k = x k := div_mul_cancel₀ _ (neg_ne_zero.mpr hkneg.ne)
    linarith
  have hsub : support (x + t • d) ⊆ support x := by
    intro i hi he
    apply hi
    simp [Pi.add_apply, he, hoff i he]
  refine ⟨x + t • d, fun i => ?_, by rw [map_add, map_smul, hd, smul_zero, add_zero, hL],
    by simpa [map_add, map_smul] using mul_nonneg ht hgain,
    (Set.ssubset_iff_of_subset hsub).mpr
      ⟨k, fun h => hkneg.ne (hoff k h), notMem_support.mpr hkill⟩⟩
  change 0 ≤ x i + t * d i
  by_cases hi : d i < 0
  · have hratio := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hlim : t * -d i ≤ x i := (le_div_iff₀ (neg_pos.mpr hi)).mp hratio
    linarith
  · exact add_nonneg (hx i) (mul_nonneg ht (le_of_not_gt hi))

/-- **A dominating vertex on the starting support.** Let $I$ be finite and $E$ a real vector space.
Let $L:\mathbb R^I\to E$ and $c:\mathbb R^I\to\mathbb R$ be linear. For $b\in E$, write
$F=\{z\in\mathbb R^I : z\ge0,\ Lz=b\}$. Suppose $c$ is bounded above on $F$.
For every $x\in F$, there is an extreme point $y$ of $F$ with $c(y)\ge c(x)$ and support
contained in the support of $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, Appendix A, Lemma A.2.11, p. 340; proved here with a
linear map for the equality constraints. Support containment records the additional conclusion
of the proof. -/
theorem exists_extremePoint_improvement_subset_support {x : ι → ℝ} (hx : 0 ≤ x) (hL : L x = b)
    (hb : BddAbove (c '' {y | 0 ≤ y ∧ L y = b})) :
    ∃ y ∈ extremePoints ℝ {w | 0 ≤ w ∧ L w = b}, c x ≤ c y ∧ support y ⊆ support x := by
  classical
  by_cases he : x ∈ extremePoints ℝ {w | 0 ≤ w ∧ L w = b}
  · exact ⟨x, he, le_rfl, Set.Subset.rfl⟩
  · obtain ⟨z, hz, hLz, hval, hs⟩ := exists_improvement_ssubset_support L c b hx hL hb he
    obtain ⟨y, hy, hc, hsy⟩ := exists_extremePoint_improvement_subset_support hz hLz hb
    exact ⟨y, hy, hval.trans hc, hsy.trans hs.subset⟩
termination_by (support x).ncard
decreasing_by exact Set.ncard_lt_ncard hs

end MathlibExt.Analysis.Convex.LPBasic
