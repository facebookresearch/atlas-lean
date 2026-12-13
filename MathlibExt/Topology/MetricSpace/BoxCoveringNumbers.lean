/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exact covering and packing counts for closed boxes

A closed ball in the maximum metric constrains each coordinate independently. Covering an
interval of width $w$ with closed radius-$r$ balls takes $\max(1,\lceil w/(2r)\rceil)$ centers.
The coordinate counts multiply: a grid of centers gives an internal cover, while a different
grid with strict separation greater than $2r$ certifies optimality even for external centers.
-/

public section

open Metric Set
open scoped NNReal ENNReal

namespace BoxCoveringNumbers

private theorem line_grids {l u r : ℝ} (hlu : l ≤ u) (hr : 0 < r) (k : ℕ)
    (hk : 0 < k) (hu : u - l ≤ 2 * r * k) (hl : k = 1 ∨ 2 * r * (k - 1 : ℝ) < u - l) :
    ∃ c p : Fin k → ℝ, (∀ j, c j ∈ Icc l u ∧ p j ∈ Icc l u) ∧
      (∀ x ∈ Icc l u, ∃ j, dist x (c j) ≤ r) ∧
      ∀ i j, i ≠ j → 2 * r < dist (p i) (p j) := by
  let c (j : Fin k) := min u (l + (2 * j.val + 1) * r)
  have cint (j : Fin k) : c j ∈ Icc l u := by
    refine ⟨le_min hlu (le_add_of_nonneg_right ?_), min_le_left ..⟩
    positivity
  have cov (x : ℝ) (hx : x ∈ Icc l u) : ∃ j, dist x (c j) ≤ r := by
    let t := (x - l) / (2 * r)
    let j := min ⌊t⌋₊ (k - 1)
    have hj : j < k := (min_le_right ..).trans_lt (by omega : k - 1 < k)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (by positivity)
    have h₁ : (j : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ht)
    have h₂ : t ≤ (j : ℝ) + 1 := by
      dsimp [j]; rw [Nat.cast_min, ← min_add_add_right]
      refine le_min (Nat.lt_floor_add_one t).le ?_
      rw [Nat.cast_pred hk, sub_add_cancel]
      exact (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith [hx.2])
    refine ⟨⟨j, hj⟩, ?_⟩; rw [Real.dist_eq, abs_le]; dsimp [c]
    have h₃ := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp h₁
    have h₄ := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp h₂
    exact ⟨by linarith [min_le_right u (l + (2 * (j : ℝ) + 1) * r)],
      sub_le_iff_le_add.mpr (by rw [add_min]; exact le_min (by linarith [hx.2]) (by linarith))⟩
  by_cases h1 : k = 1
  · subst k; exact ⟨c, fun _ => l, fun j => ⟨cint j, left_mem_Icc.mpr hlu⟩, cov,
      fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hden : 0 < (k : ℝ) - 1 := by
    apply sub_pos.mpr; exact_mod_cast (show 1 < k by omega)
  let s := (u - l) / ((k : ℝ) - 1)
  have hs : 2 * r < s := (lt_div_iff₀ hden).mpr (hl.resolve_left h1)
  have hse : ((k : ℝ) - 1) * s = u - l := by dsimp [s]; field_simp
  have hpos : 0 ≤ s := by linarith
  let p (j : Fin k) := l + j.val * s
  have hlt {i j : Fin k} (h : i < j) : 2 * r < p j - p i := by
    have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    dsimp [p]; linarith [mul_le_mul_of_nonneg_right hij hpos]
  refine ⟨c, p, fun j => ⟨cint j, ?_⟩, cov, ?_⟩
  · have hj : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hpos),
      by dsimp [p]; nlinarith [mul_le_mul_of_nonneg_right hj hpos]⟩
  · intro i j hij; rw [Real.dist_eq, lt_abs]; rcases lt_or_gt_of_ne hij with h | h
    · right; linarith [hlt h]
    · exact Or.inl (hlt h)

/-- **Exact covering and packing numbers of a closed box in the maximum metric.**
Let $B=\prod_i[l_i,u_i]$ be a nonempty box in finite real coordinate space with the maximum
metric. For $r>0$ put $k_i=\max(1,\lceil(u_i-l_i)/(2r)\rceil)$. The minimum numbers of closed
radius-$r$ balls covering $B$ with centers inside $B$ or anywhere in the space, and the largest
size of a subset of $B$ with pairwise distances strictly greater than $2r$, all equal
$\prod_i k_i$.

Source: proved here. -/
theorem box_counts {ι : Type*} [Fintype ι] {l u : ι → ℝ} (hlu : l ≤ u)
    {r : ℝ≥0} (hr : 0 < r) :
    let K : ℕ := ∏ i, max 1 ⌈(u i - l i) / (2 * (r : ℝ))⌉₊
    coveringNumber r (Icc l u) = K ∧ externalCoveringNumber r (Icc l u) = K ∧
      packingNumber (2 * r) (Icc l u) = K := by
  classical
  let k (i : ι) := max 1 ⌈(u i - l i) / (2 * (r : ℝ))⌉₊
  have hr' : 0 < (r : ℝ) := hr
  have hgr (i : ι) := line_grids (hlu i) hr' (k i) (by dsimp [k]; omega)
    (by have h : ⌈(u i - l i) / (2 * (r : ℝ))⌉₊ ≤ k i := le_max_right ..
        have h' := (Nat.le_ceil ((u i - l i) / (2 * (r : ℝ)))).trans (Nat.cast_le.mpr h)
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))).mp h'])
    (by apply or_iff_not_imp_left.mpr; intro h
        have he : k i = ⌈(u i - l i) / (2 * (r : ℝ))⌉₊ := by dsimp [k] at *; omega
        have hn := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr (hlu i))
          (by positivity : 0 ≤ 2 * (r : ℝ)))
        rw [← he] at hn
        have hd : (k i : ℝ) - 1 < (u i - l i) / (2 * (r : ℝ)) := by linarith
        linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (r : ℝ))).mp hd])
  choose c p hmem hcov hsep using hgr
  let C (j : ∀ i, Fin (k i)) (i : ι) := c i (j i)
  let P (j : ∀ i, Fin (k i)) (i : ι) := p i (j i)
  have hmC : range C ⊆ Icc l u := range_subset_iff.mpr fun j =>
    ⟨fun i => (hmem i (j i)).1.1, fun i => (hmem i (j i)).1.2⟩
  have hmP : range P ⊆ Icc l u := range_subset_iff.mpr fun j =>
    ⟨fun i => (hmem i (j i)).2.1, fun i => (hmem i (j i)).2.2⟩
  have hc : IsCover r (Icc l u) (range C) := by
    apply isCover_iff_subset_iUnion_closedBall.mpr; intro x hx
    choose j hj using fun i => hcov i (x i) ⟨hx.1 i, hx.2 i⟩
    exact mem_iUnion₂.mpr ⟨C j, ⟨j, rfl⟩, (dist_pi_le_iff r.coe_nonneg).mpr hj⟩
  have far {i j : ∀ i, Fin (k i)} (h : i ≠ j) : 2 * (r : ℝ) < dist (P i) (P j) := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    exact (hsep a _ _ ha).trans_le (dist_le_pi_dist (P i) (P j) a)
  have hinj : P.Injective := fun i j he => by
    by_contra h; have hh := far h; rw [he, dist_self] at hh; linarith
  have hp : IsSeparated ((2 * r : ℝ≥0) : ℝ≥0∞) (range P) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    exact_mod_cast far (ne_of_apply_ne _ hij)
  let K : ℕ := ∏ i, k i
  have hk : ENat.card (∀ i, Fin (k i)) = K := by
    simp [K, ENat.card_eq_coe_fintype_card, Fintype.card_pi]
  have he : (range C).encard ≤ K := by
    rw [← hk, ← encard_univ, ← image_univ]; exact encard_image_le ..
  have h₁ := (hc.coveringNumber_le_encard hmC).trans he
  have h₂ := (hk ▸ hinj.encard_range.symm.le).trans (hp.encard_le_packingNumber hmP)
  have h₃ := packingNumber_two_mul_le_externalCoveringNumber r (Icc l u)
  have h₄ := externalCoveringNumber_le_coveringNumber r (Icc l u)
  exact ⟨le_antisymm h₁ (h₂.trans (h₃.trans h₄)), le_antisymm (h₄.trans h₁) (h₂.trans h₃),
    le_antisymm (h₃.trans (h₄.trans h₁)) h₂⟩

/-- **Allocating a fixed covering budget across the sides of a box.**
Let $B=\prod_i[l_i,u_i]$ be a nonempty closed box with the maximum metric, $r>0$ and
$m\in\mathbb N$. At most $m$ closed balls of radius $r$ with unrestricted centers cover $B$ if
and only if there are positive integers $q_i$ with $\prod_iq_i\le m$ and $u_i-l_i\le2rq_i$
for every coordinate.

Source: proved here. -/
theorem budget_iff {ι : Type*} [Fintype ι] {l u : ι → ℝ} (hlu : l ≤ u)
    {r : ℝ≥0} (hr : 0 < r) (m : ℕ) : externalCoveringNumber r (Icc l u) ≤ m ↔
      ∃ q : ι → ℕ, (∀ i, 0 < q i) ∧ (∏ i, q i) ≤ m ∧ ∀ i, u i - l i ≤ 2 * r * q i := by
  rw [(box_counts hlu hr).2.1, Nat.cast_le]
  let k (i : ι) := max 1 ⌈(u i - l i) / (2 * (r : ℝ))⌉₊
  have hr' : 0 < 2 * (r : ℝ) := mul_pos (by norm_num) hr
  constructor
  · intro h; refine ⟨k, fun i => by dsimp [k]; omega, h, fun i => ?_⟩
    have he := (Nat.le_ceil ((u i - l i) / (2 * (r : ℝ)))).trans
      (Nat.cast_le.mpr (le_max_right 1 _))
    simpa only [mul_comm (2 * (r : ℝ))] using (div_le_iff₀ hr').mp he
  · rintro ⟨q, hq, hm, hw⟩
    refine (Finset.prod_le_prod (fun i _ => max_le (hq i) (Nat.ceil_le.mpr ?_))).trans hm
    exact (div_le_iff₀ hr').mpr (by linarith [hw i])

end BoxCoveringNumbers
