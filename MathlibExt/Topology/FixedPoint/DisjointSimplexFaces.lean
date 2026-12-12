/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathlibExt.Analysis.Convex.KKM
import MathlibExt.Topology.BrouwerFixedPoint
import Mathlib.Tactic

/-! # A disjoint-face obstruction on the probability simplex -/

public section

open Convexity Finset Set

namespace MathlibExt.Topology.DisjointSimplexFaces

variable {n : ℕ}

local notation "Δ" => StdSimplex ℝ (Fin (n + 1))

private theorem pos_weight (x : Δ) : ∃ i, 0 < x.weights i := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (x.total_of_fintype.trans_ne one_ne_zero)
  exact ⟨i, lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi)⟩

private theorem weight_ext {x y : Δ} (h : ∀ i, x.weights i = y.weights i) : x = y :=
  StdSimplex.ext (Finsupp.ext h)

private theorem weight_lt {x y : Δ} (hne : x ≠ y) : ∃ i, y.weights i < x.weights i := by
  by_contra! h
  exact hne (weight_ext fun i => (sum_eq_sum_iff_of_le (s := univ) (fun j _ => h j)).mp
    (x.total_of_fintype.trans y.total_of_fintype.symm) i (mem_univ i))

/-- **A simplex point supported on its own minimum-cost labels.**
On the standard real $n$-simplex, $n\ge0$, let each vertex label $i$ have a continuous
real cost $c_i(x)$ depending on the point $x$. There is a point whose positive barycentric
weights occur only at labels of minimum cost there. Neither monotonicity of the costs nor
uniqueness of a minimizing label is assumed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.4, p. 113, asks for a Sperner argument for nonretraction. The continuous-cost
support lemma is derived here using the library's Sperner-based KKM theorem. -/
theorem exists_supported_on_minima (c : Fin (n + 1) → Δ → ℝ) (hc : ∀ i, Continuous (c i)) :
    ∃ x : Δ, ∀ i, 0 < x.weights i → ∀ j, c i x ≤ c j x := by
  let m (x : Δ) := ∑ i, x.weights i * c i x
  have hm : Continuous m := continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).mul (hc i)
  let F (i : Fin (n + 1)) := {x : Δ | m x ≤ c i x}
  have avg (x : Δ) : ∑ i, x.weights i * m x = m x := by rw [← sum_mul, x.total_of_fintype, one_mul]
  have cover (x : Δ) : ∃ i, 0 < x.weights i ∧ x ∈ F i := by
    by_contra! none
    have lt (i) (h : 0 < x.weights i) : c i x < m x := lt_of_not_ge (none i h)
    have le (i) : x.weights i * c i x ≤ x.weights i * m x := by
      rcases (x.weights_nonneg i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (lt i h).le h.le
    obtain ⟨j, hj⟩ := pos_weight x
    have contra := sum_lt_sum (s := univ) (fun i _ => le i)
      ⟨j, mem_univ j, mul_lt_mul_of_pos_left (lt j hj) hj⟩
    rw [avg] at contra; exact lt_irrefl (m x) contra
  obtain ⟨x, hx⟩ := MathlibExt.Analysis.Convex.KKM.kkm_lemma F
    (fun i => isClosed_le hm (hc i)) cover
  have le (i) : x.weights i * m x ≤ x.weights i * c i x :=
    mul_le_mul_of_nonneg_left (hx i) (x.weights_nonneg _)
  have eq := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => le i)).mp (avg x)
  refine ⟨x, fun i hi j => ?_⟩
  exact ((mul_left_cancel₀ hi.ne' (eq i (mem_univ i))).symm.le).trans (hx j)

/-- **A simplex boundary map reaches a disjoint face and attains error two.**
Let $f$ be a continuous self-map of the standard real $n$-simplex whose image lies in its
simplicial boundary: at each output at least one weight is zero. Some boundary point $x$ and
its image have disjoint supports: for every label $i$, either $x_i=0$ or $f(x)_i=0$. On the
boundary the greatest barycentric $\ell^1$ displacement $\sum_i|x_i-f(x)_i|$ is exactly two.
In particular no such map fixes the boundary pointwise. For $n=0$ no boundary-valued map
exists because the sole weight is one.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.4, p. 113, asks to rule out a simplex retraction using Sperner's lemma. The
disjoint-support witness and exact error for arbitrary boundary-valued maps are derived here. -/
theorem disjoint_support_boundary_error (f : Δ → Δ) (hf : Continuous f)
    (into : ∀ x, ∃ j, (f x).weights j = 0) :
    (∃ x : Δ, (∃ j, x.weights j = 0) ∧ ∀ i, x.weights i = 0 ∨ (f x).weights i = 0) ∧
    IsGreatest {r : ℝ | ∃ x : Δ, (∃ j, x.weights j = 0) ∧
      ∑ i, |x.weights i - (f x).weights i| = r} 2 ∧
    ¬ (∀ x : Δ, (∃ j, x.weights j = 0) → f x = x) := by
  obtain ⟨x, hx⟩ := exists_supported_on_minima (fun i x => (f x).weights i)
    (fun i => (StdSimplex.continuous_weights_apply ℝ i).comp hf)
  obtain ⟨k, hk⟩ := into x
  have sep (i) : x.weights i = 0 ∨ (f x).weights i = 0 := by
    by_cases hi : x.weights i = 0
    · exact Or.inl hi
    · exact Or.inr ((hx i (lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi)) k).trans_eq hk
        |>.antisymm ((f x).weights_nonneg _))
  obtain ⟨j, hj⟩ := pos_weight (f x)
  have bd : ∃ i, x.weights i = 0 := ⟨j, (sep j).resolve_right hj.ne'⟩
  have total (y : Δ) : ∑ i, (y.weights i + (f y).weights i) = 2 := by
    rw [sum_add_distrib, y.total_of_fintype, (f y).total_of_fintype]; norm_num
  have bound (y : Δ) : ∑ i, |y.weights i - (f y).weights i| ≤ 2 := by
    rw [← total y]; apply sum_le_sum; intro i _
    simpa only [abs_of_nonneg (y.weights_nonneg _), abs_of_nonneg ((f y).weights_nonneg _)] using
      abs_sub (y.weights i) ((f y).weights i)
  have att : ∑ i, |x.weights i - (f x).weights i| = 2 := by
    rw [← total x]; apply sum_congr rfl; intro i _
    rcases sep i with h | h <;> simp [h, abs_of_nonneg (x.weights_nonneg _),
      abs_of_nonneg ((f x).weights_nonneg _)]
  refine ⟨⟨x, bd, sep⟩, ⟨⟨x, bd, att⟩, ?_⟩, ?_⟩
  · rintro _ ⟨y, _, rfl⟩; exact bound y
  · intro ret; rw [ret x bd] at att; simp at att

/-- **Simplex nonretraction implies Brouwer's fixed-point conclusion.**
Fix the standard real simplex with $n+1$ vertices, $n\ge0$. Assume no continuous self-map
lands in its boundary and fixes every boundary point, where a zero barycentric weight means
membership in the boundary. Then every continuous self-map of the simplex fixes a point.
The obstruction is an explicit hypothesis: this implication does not invoke a fixed-point
theorem. It applies with the preceding disjoint-support obstruction.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.4, p. 113, asks to deduce Brouwer after the simplex nonretraction step. The
coordinate construction establishing this implication is supplied here. -/
theorem fixed_point_of_boundary_obstruction (noRet : ¬ ∃ g : Δ → Δ, Continuous g ∧
    (∀ x, ∃ i, (g x).weights i = 0) ∧ (∀ x, (∃ i, x.weights i = 0) → g x = x))
    (f : Δ → Δ) (hf : Continuous f) : ∃ x : Δ, f x = x := by
  classical
  by_contra! none
  apply noRet
  let p (x : Δ) := univ.sup' univ_nonempty (fun i => x.weights i - (f x).weights i)
  have pc : Continuous p := Continuous.finset_sup'_apply _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).sub
      ((StdSimplex.continuous_weights_apply ℝ i).comp hf)
  have pp (x : Δ) : 0 < p x := by
    obtain ⟨i, hi⟩ := weight_lt (Ne.symm (none x))
    exact (sub_pos.mpr hi).trans_le (le_sup' (fun j => x.weights j - (f x).weights j) (mem_univ i))
  let q (x : Δ) (i : Fin (n+1)) := (f x).weights i + p x / 2
  have qp x i : 0 < q x i := add_pos_of_nonneg_of_pos ((f x).weights_nonneg _) (half_pos (pp x))
  have qc i : Continuous (fun x => q x i) :=
    ((StdSimplex.continuous_weights_apply ℝ i).comp hf).add (pc.div_const _)
  let t (x : Δ) := univ.inf' univ_nonempty (fun i => x.weights i / q x i)
  have tc : Continuous t := Continuous.finset_inf'_apply _ (fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).div (qc i) (fun x => (qp x i).ne'))
  let w (x : Δ) (i : Fin (n+1)) := x.weights i - t x * q x i
  have nn x i : 0 ≤ w x i := sub_nonneg.mpr ((le_div_iff₀ (qp x i)).mp (inf'_le _ (mem_univ i)))
  have hasZero x : ∃ i, w x i = 0 := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => x.weights i / q x i)
    exact ⟨i, by change x.weights i - t x * q x i = 0; rw [show t x = _ from hi,
      div_mul_cancel₀ _ (qp x i).ne', sub_self]⟩
  have den (x : Δ) : 0 < ∑ i, w x i := by
    obtain ⟨j, hj⟩ := weight_lt (none x)
    have t_lt : t x < 1 := (inf'_le _ (mem_univ j)).trans_lt
      ((div_lt_one (qp x j)).mpr (by dsimp [q]; linarith [pp x]))
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => x.weights i - (f x).weights i)
    change p x = _ at hi
    apply (sum_pos_iff_of_nonneg (fun i _ => nn x i)).mpr
    refine ⟨i, mem_univ i, ?_⟩
    have small := mul_lt_mul_of_pos_right t_lt (qp x i)
    dsimp only [w, q] at *; linarith [pp x]
  have wc i : Continuous fun x => w x i :=
    (StdSimplex.continuous_weights_apply ℝ i).sub (tc.mul (qc i))
  let g (x : Δ) := MathlibExt.Topology.BrouwerFixedPoint.ofFun
    (fun i => w x i / ∑ j, w x j) (fun i => div_nonneg (nn x i) (den x).le)
    (by rw [← sum_div, div_self (den x).ne'])
  have wg (x : Δ) (i) : (g x).weights i = w x i / ∑ j, w x j := by
    apply MathlibExt.Topology.BrouwerFixedPoint.ofFun_weights
  refine ⟨g, MathlibExt.Topology.BrouwerFixedPoint.continuous_of_continuous_weights
    (fun i => (wc i).div (continuous_finsetSum _ (fun j _ => wc j)) (fun x => (den x).ne')), ?_, ?_⟩
  · intro x; obtain ⟨i, hi⟩ := hasZero x; exact ⟨i, by rw [wg, hi, zero_div]⟩
  · rintro x ⟨j, hj⟩
    have tz : t x = 0 := le_antisymm (by
      have h : t x ≤ x.weights j / q x j := inf'_le _ (mem_univ _); simpa [hj] using h)
      (le_inf' _ _ (fun i _ => div_nonneg (x.weights_nonneg _) (qp x i).le))
    apply weight_ext; intro i
    simp [wg, w, tz, x.total_of_fintype]

end MathlibExt.Topology.DisjointSimplexFaces
