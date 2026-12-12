/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Isometric interpolation on a finite set of separated sites

Finite samples on a compact metric space admit a linear interpolator preserving the sup norm.
The distance of a closest pair of sites determines the least uniform Lipschitz bound relative
to the norm of the sample data. In contrast, finite samples alone cannot approximate the full
unit ball of continuous functions with worst-case error strictly below one at a missed point.
-/

public section

open Set Metric

namespace DisjointSampleInterpolation

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

private noncomputable abbrev hat (r : ℝ) (c x : X) := max (r - dist x c) 0

private noncomputable abbrev blend (p : ι → X) (r : ℝ) (a : ι → ℝ) (x : X) :=
  ∑ i, a i * hat r (p i) x

private theorem hat_diff (r : ℝ) (c x y : X) : |hat r c x - hat r c y| ≤ dist x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (r - dist x c) - (r - dist y c) = -(dist x c - dist y c) by ring, abs_neg]
  exact abs_dist_sub_le x y c

omit [Fintype ι] in
private theorem isolated {p : ι → X} {r : ℝ} (hs : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    {x : X} {i : ι} (hi : dist x (p i) < r) {j : ι} (hj : j ≠ i) : r ≤ dist x (p j) := by
  have h := dist_triangle (p i) x (p j)
  rw [dist_comm (p i) x] at h; linarith [hs i j hj.symm]

private theorem eval_one {p : ι → X} {r : ℝ} {x : X} (a : ι → ℝ) (i : ι)
    (H : ∀ j, j ≠ i → r ≤ dist x (p j)) : blend p r a x = a i * hat r (p i) x := by
  classical
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj; rw [hat, max_eq_right (sub_nonpos.mpr (H j hj)), mul_zero]

private theorem eval_none {p : ι → X} {r : ℝ} (a : ι → ℝ) {x : X}
    (h : ∀ i, r ≤ dist x (p i)) : blend p r a x = 0 := by
  apply Finset.sum_eq_zero; intro i _; rw [hat, max_eq_right (sub_nonpos.mpr (h i)), mul_zero]

private theorem blend_bound {p : ι → X} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j)) (a : ι → ℝ) (x : X) :
    |blend p r a x| ≤ ‖a‖ * r := by
  by_cases h : ∃ i, dist x (p i) < r
  · obtain ⟨i, hi⟩ := h
    rw [eval_one a i (fun _ hj => isolated hs hi hj), abs_mul,
      abs_of_nonneg (show 0 ≤ hat r (p i) x from le_max_right ..)]
    exact mul_le_mul (norm_le_pi_norm a i) (max_le (sub_le_self _ dist_nonneg) hr)
      (le_max_right ..) (norm_nonneg _)
  · push Not at h; rw [eval_none a h, abs_zero]; positivity

private theorem blend_diff {p : ι → X} {r : ℝ} (hs : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j))
    (a : ι → ℝ) (x y : X) : |blend p r a x - blend p r a y| ≤ ‖a‖ * dist x y := by
  have same (i : ι) (hx : ∀ j, j ≠ i → r ≤ dist x (p j))
      (hy : ∀ j, j ≠ i → r ≤ dist y (p j)) :
      |blend p r a x - blend p r a y| ≤ ‖a‖ * dist x y := by
    rw [eval_one a i hx, eval_one a i hy, ← mul_sub, abs_mul]
    exact mul_le_mul (norm_le_pi_norm a i) (hat_diff r (p i) x y) (abs_nonneg _) (norm_nonneg _)
  by_cases hx : ∃ i, dist x (p i) < r <;> by_cases hy : ∃ j, dist y (p j) < r
  · obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy
    by_cases hij : i = j
    · subst j; exact same i (fun _ hk => isolated hs hi hk) (fun _ hk => isolated hs hj hk)
    rw [eval_one a i (fun _ hk => isolated hs hi hk), eval_one a j (fun _ hk => isolated hs hj hk)]
    have hxy := dist_triangle4 (p i) x y (p j)
    rw [dist_comm (p i) x] at hxy
    have hg : hat r (p i) x + hat r (p j) y ≤ dist x y := by
      rw [hat, hat, max_eq_left (sub_nonneg.mpr hi.le), max_eq_left (sub_nonneg.mpr hj.le)]
      linarith [hs i j hij]
    calc
      _ ≤ |a i * hat r (p i) x| + |a j * hat r (p j) y| := abs_sub _ _
      _ ≤ ‖a‖ * (hat r (p i) x + hat r (p j) y) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ hat r (p i) x from le_max_right ..),
          abs_of_nonneg (show 0 ≤ hat r (p j) y from le_max_right ..), mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (le_max_right ..))
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm a j) (le_max_right ..))
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
  · obtain ⟨i, hi⟩ := hx; push Not at hy
    exact same i (fun _ hj => isolated hs hi hj) (fun j _ => hy j)
  · obtain ⟨j, hj⟩ := hy; push Not at hx
    exact same j (fun i _ => hx i) (fun _ hi => isolated hs hj hi)
  · push Not at hx hy; rw [eval_none a hx, eval_none a hy, sub_self, abs_zero]; positivity

/-- **Sup-norm isometric interpolation with a separation-dependent Lipschitz bound.**
Let $p_i$ be finitely many sites at pairwise distances at least $\delta>0$ in a compact
pseudometric space $X$. There is a linear isometry $E$ from real sample vectors with the sup
norm to $C(X,\mathbb R)$ such that $(Ea)(p_i)=a_i$ and $Ea$ is $(2\|a\|_\infty/\delta)$-Lipschitz.
The interpolant vanishes outside the union of the open balls of radius $\delta/2$ at the sites.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.5, p. 18, asks for infinite dimensionality of $C([0,1],\mathbb R)$. The exercise hints at
functions nonzero in disjoint intervals. The isometric interpolation theorem and Lipschitz
bound on general compact pseudometric spaces are derived here from that idea. -/
theorem isometric_interpolation [CompactSpace X] (p : ι → X) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (p i) (p j)) :
    ∃ E : (ι → ℝ) →ₗᵢ[ℝ] C(X, ℝ), (∀ a i, E a (p i) = a i) ∧
      (∀ a x y, |E a x - E a y| ≤ (2 / δ) * ‖a‖ * dist x y) ∧
      ∀ a x, (∀ i, δ / 2 ≤ dist x (p i)) → E a x = 0 := by
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : ∀ i j, i ≠ j → 2 * r ≤ dist (p i) (p j) := by
    intro i j hij; dsimp only [r]; linarith [hsep i j hij]
  let T : (ι → ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun a => ⟨fun x => blend p r a x / r, by unfold blend hat; fun_prop⟩
      map_add' := by
        intro a b; ext x; change (∑ i, (a i + b i) * _) / r = _
        simp only [add_mul, Finset.sum_add_distrib, add_div]; rfl
      map_smul' := by
        intro c a; ext x; change (∑ i, (c * a i) * _) / r = c * ((∑ i, a i * _) / r)
        simp only [mul_assoc, ← Finset.mul_sum]; ring }
  have sample (a : ι → ℝ) (i : ι) : T a (p i) = a i := by
    change blend p r a (p i) / r = a i
    have hi : dist (p i) (p i) < r := by simpa using hr
    rw [eval_one a i (fun _ hj => isolated hs hi hj), hat, dist_self, sub_zero,
      max_eq_left hr.le, mul_div_cancel_right₀ _ hr.ne']
  have iso (a : ι → ℝ) : ‖T a‖ = ‖a‖ := by
    apply le_antisymm
    · apply ((T a).norm_le (norm_nonneg a)).mpr; intro x
      change |blend p r a x / r| ≤ ‖a‖
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact blend_bound hr.le hs a x
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr; intro i
      rw [← sample a i]; exact (T a).norm_coe_le_norm (p i)
  refine ⟨⟨T, iso⟩, sample, ?_, ?_⟩
  · intro a x y; change |blend p r a x / r - blend p r a y / r| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    convert blend_diff hs a x y using 1; dsimp [r]; field_simp
  · intro a x hx; change blend p r a x / r = 0; rw [eval_none a hx, zero_div]

/-- **Sharp Lipschitz cost of interpolation at a closest pair of sites.**
Suppose a finite set of sites in a compact pseudometric space has minimum pairwise distance
$\delta>0$, attained by two distinct sites. Among all rules $E$ that interpolate every real
sample vector $a$, the least constant $K$ for which every $Ea$ is $K\|a\|_\infty$-Lipschitz
is $2/\delta$. The lower bound does not assume the rule is linear.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.5, p. 18, suggests using disjoint supports in $C([0,1],\mathbb R)$. The sharp cost for
separated data, including the lower bound for nonlinear rules, is derived here. -/
theorem least_lipschitz_factor [CompactSpace X] (p : ι → X) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (p i) (p j)) (hpair : ∃ i j, i ≠ j ∧ dist (p i) (p j) = δ) :
    IsLeast {K : ℝ | ∃ E : (ι → ℝ) → X → ℝ, (∀ a i, E a (p i) = a i) ∧
      ∀ a x y, |E a x - E a y| ≤ K * ‖a‖ * dist x y} (2 / δ) := by
  classical
  obtain ⟨T, hT, hL, -⟩ := isometric_interpolation p hδ hsep
  refine ⟨⟨fun a x => T a x, hT, hL⟩, ?_⟩
  rintro K ⟨E, he, hK⟩
  obtain ⟨i, j, hij, hd⟩ := hpair
  let a (k : ι) : ℝ := if k = i then 1 else -1
  have ha : ‖a‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro k; dsimp [a]; split <;> norm_num
    · simpa [a] using norm_le_pi_norm a i
  have h := hK a (p i) (p j)
  rw [he, he, hd, ha, mul_one] at h
  apply (div_le_iff₀ hδ).mpr; norm_num [a, hij.symm] at h; exact h

/-- **The space of real continuous functions on an infinite compact metric space.**
If $X$ is an infinite compact metric space, $C(X,\mathbb R)$ is not finite-dimensional over
$\mathbb R$. In particular this holds for the closed unit interval with pointwise operations.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.5, p. 18, poses the unit-interval case and hints at functions nonzero on disjoint
intervals. The extension to infinite compact metric spaces is derived here. -/
theorem not_finiteDimensional (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Infinite Y] :
    ¬ FiniteDimensional ℝ C(Y, ℝ) := by
  classical
  intro hfin
  let _ : Module.Finite ℝ C(Y, ℝ) := hfin
  let n := Module.finrank ℝ C(Y, ℝ)
  let p : Fin (n + 1) ↪ Y := Fin.valEmbedding.trans (Infinite.natEmbedding Y)
  let d (ij : Fin (n + 1) × Fin (n + 1)) :=
    if ij.1 = ij.2 then (1 : ℝ) else dist (p ij.1) (p ij.2)
  have hd (ij) : 0 < d ij := by
    dsimp only [d]; split
    · exact zero_lt_one
    · exact dist_pos.mpr (p.injective.ne ‹_›)
  obtain ⟨ij, -, hm⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hs (i j : Fin (n + 1)) (h : i ≠ j) : d ij ≤ dist (p i) (p j) := by
    simpa only [d, ite_eq_right h] using hm (i, j) (Finset.mem_univ _)
  obtain ⟨T, -⟩ := isometric_interpolation (⇑p) (hd ij) hs
  have H := LinearMap.finrank_le_finrank_of_injective (f := T.toLinearMap) T.injective
  rw [Module.finrank_fin_fun] at H
  exact Nat.not_succ_le_self n H

/-- **Sharp worst-case recovery error from samples missing a point.**
In a compact metric space $X$, suppose a finite family of sample sites misses at least one
point. Among all rules sending the sampled values to a continuous real function, the least
uniform worst-case error over the closed unit ball of $C(X,\mathbb R)$ is one. The rules
need not be linear or interpolate the data.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.5, p. 18, hints at functions vanishing outside disjoint intervals. The recovery bound
from functions vanishing at all sampled points is derived here. -/
theorem least_recovery_error {Y κ : Type*} [MetricSpace Y] [CompactSpace Y] [Finite κ] (p : κ → Y)
    {z : Y} (hz : z ∉ range p) :
    IsLeast {K : ℝ | ∃ A : (κ → ℝ) → C(Y, ℝ), ∀ f : C(Y, ℝ), ‖f‖ ≤ 1 →
      ‖A (fun i => f (p i)) - f‖ ≤ K} 1 := by
  refine ⟨⟨fun _ => 0, fun f hf => by simpa using hf⟩, ?_⟩
  rintro K ⟨A, hA⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (finite_range p).isClosed.isOpen_compl z hz
  let g : C(Y, ℝ) := ⟨fun x => hat r z x / r, by unfold hat; fun_prop⟩
  have gz : g z = 1 := by change max (r - dist z z) 0 / r = 1; simp [hr.le, hr.ne']
  have gn : ‖g‖ ≤ 1 := by
    apply (g.norm_le zero_le_one).mpr; intro x
    change |hat r z x / r| ≤ 1
    rw [abs_div, abs_of_nonneg (show 0 ≤ hat r z x from le_max_right ..),
      abs_of_pos hr, div_le_one hr]
    exact max_le (sub_le_self _ dist_nonneg) hr.le
  have gp (i : κ) : g (p i) = 0 := by
    have h : r ≤ dist (p i) z := le_of_not_gt fun h => hb h ⟨i, rfl⟩
    change max (r - dist (p i) z) 0 / r = 0; rw [max_eq_right (sub_nonpos.mpr h), zero_div]
  have h₁ := ((A (fun i => g (p i)) - g).norm_coe_le_norm z).trans (hA g gn)
  have h₂ := ((A (fun i => (-g) (p i)) - (-g)).norm_coe_le_norm z).trans (hA (-g) (by simpa))
  simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply, gp, neg_zero, gz,
    Real.norm_eq_abs] at h₁ h₂
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

end DisjointSampleInterpolation
