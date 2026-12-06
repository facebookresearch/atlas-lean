/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Convex.FinsetSum

/-!
# Log-concavity of a product of affine functions of one real variable

For finitely many affine functions `x ↦ u j + v j * x` of a real variable, let
`affineProd u v x = ∏ j, (u j + v j * x)`, and for a set `D ⊆ ℝ` let `positivitySet u v D` be the
points of `D` at which every factor is positive. This file proves:

* `convex_positivitySet`: `positivitySet u v D` is convex (an interval) when `D` is.
* `concaveOn_log_affineProd`: `x ↦ log (affineProd u v x)` is concave on `positivitySet u v D`,
  since each `log (u j + v j * x)` is the logarithm of a positive affine function there.
* `strictConcaveOn_log_affineProd`: it is strictly concave there as soon as some slope `v j₀` is
  nonzero.
* `affineProd_rpow_mul_rpow_le`: wherever every factor is nonnegative, the product is log-concave
  in the multiplicative form `F x ^ (1 - t) * F y ^ t ≤ F ((1 - t) * x + t * y)` for
  `t ∈ [0, 1]`, which is the concavity of the extended-valued logarithm (`log 0 = -∞`) and needs
  no positivity.
* `existsUnique_isMaxOn_affineProd`: on a compact interval `[a, b]` on which every factor is
  nonnegative, with some point of positivity and some nonzero slope, the product has exactly one
  maximizer, and it lies in the positivity set (`mem_positivitySet_of_isMaxOn`).

Lean's `Real.log 0 = 0` is never used to read a logarithm at a zero of the product: the concavity
statements are on the positivity set, and the statement on `D` is multiplicative.

## References

* J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing sensitivity and
  controlling false discovery rate in somatic indel discovery*, Genome Biology 21 (2020), 98,
  Theorem 2: the likelihood of the cancer allele frequency is such a product, each tumour-read
  factor of Eq. (39) being affine in that frequency.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.AffineProductLogConcave

open Set Real

variable {ι : Type*}

/-- The product `x ↦ ∏ j, (u j + v j * x)` of finitely many affine functions of `x : ℝ` (the empty
product is `1`). -/
def affineProd [Fintype ι] (u v : ι → ℝ) (x : ℝ) : ℝ := ∏ j, (u j + v j * x)

/-- The points of `D` at which every factor `u j + v j * x` is positive. -/
def positivitySet (u v : ι → ℝ) (D : Set ℝ) : Set ℝ := {x ∈ D | ∀ j, 0 < u j + v j * x}

/-- An affine function of one real variable commutes with two-point convex combinations. -/
private theorem affine_combo (c d x y a b : ℝ) (hab : a + b = 1) :
    c + d * (a * x + b * y) = a * (c + d * x) + b * (c + d * y) := by
  linear_combination (-c) * hab

/-- **The positivity set is an interval.** If `D ⊆ ℝ` is convex, so is the set of points of `D`
at which every factor `u j + v j * x` is positive. -/
theorem convex_positivitySet {D : Set ℝ} (hD : Convex ℝ D) (u v : ι → ℝ) :
    Convex ℝ (positivitySet u v D) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hD hx.1 hy.1 ha hb hab, fun j => ?_⟩
  simp only [smul_eq_mul]
  rw [affine_combo _ _ _ _ _ _ hab]
  have h1 := hx.2 j
  have h2 := hy.2 j
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith
  · have := mul_pos ha' h1
    nlinarith [mul_nonneg hb h2.le]

/-- **The logarithm of a positive affine function is concave.** If `c + d * x > 0` on a convex set
`S`, then `x ↦ log (c + d * x)` is concave on `S`. -/
theorem concaveOn_log_affine {S : Set ℝ} (hS : Convex ℝ S) (c d : ℝ)
    (hpos : ∀ x ∈ S, 0 < c + d * x) : ConcaveOn ℝ S (fun x => log (c + d * x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 (hpos x hx)) (mem_Ioi.2 (hpos y hy))
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [affine_combo _ _ _ _ _ _ hab]

/-- **The logarithm of a nonconstant positive affine function is strictly concave.** If
`c + d * x > 0` on a convex set `S` and `d ≠ 0`, then `x ↦ log (c + d * x)` is strictly concave on
`S`. -/
theorem strictConcaveOn_log_affine {S : Set ℝ} (hS : Convex ℝ S) (c : ℝ) {d : ℝ} (hd : d ≠ 0)
    (hpos : ∀ x ∈ S, 0 < c + d * x) : StrictConcaveOn ℝ S (fun x => log (c + d * x)) := by
  refine ⟨hS, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hne : c + d * x ≠ c + d * y := fun h => hxy (mul_left_cancel₀ hd (add_left_cancel h))
  have h := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 (hpos x hx)) (mem_Ioi.2 (hpos y hy)) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [affine_combo _ _ _ _ _ _ hab]

/-- On the positivity set, the logarithm of the product is the sum of the logarithms. -/
theorem log_affineProd [Fintype ι] {u v : ι → ℝ} {D : Set ℝ} {x : ℝ}
    (hx : x ∈ positivitySet u v D) :
    log (affineProd u v x) = ∑ j, log (u j + v j * x) :=
  Real.log_prod fun j _ => (hx.2 j).ne'

/-- The product is positive on the positivity set. -/
theorem affineProd_pos [Fintype ι] {u v : ι → ℝ} {D : Set ℝ} {x : ℝ}
    (hx : x ∈ positivitySet u v D) :
    0 < affineProd u v x :=
  Finset.prod_pos fun j _ => hx.2 j

/-- **Log-concavity on the positivity set.** For a convex `D ⊆ ℝ`, `x ↦ log (affineProd u v x)` is
concave on the points of `D` at which every factor is positive. -/
theorem concaveOn_log_affineProd [Fintype ι] {D : Set ℝ} (hD : Convex ℝ D) (u v : ι → ℝ) :
    ConcaveOn ℝ (positivitySet u v D) (fun x => log (affineProd u v x)) := by
  have hS := convex_positivitySet hD u v
  have hsum : ConcaveOn ℝ (positivitySet u v D) (fun x => ∑ j, log (u j + v j * x)) := by
    rw [← neg_convexOn_iff]
    have := MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum hS
      (g := fun j x => -log (u j + v j * x)) Finset.univ fun j _ =>
        neg_convexOn_iff.2 (concaveOn_log_affine hS (u j) (v j) fun x hx => hx.2 j)
    convert this using 1
    funext x
    simp [Finset.sum_neg_distrib]
  exact hsum.congr fun x hx => (log_affineProd hx).symm

/-- **Strict log-concavity on the positivity set.** For a convex `D ⊆ ℝ` and some index `j₀` with
nonzero slope `v j₀ ≠ 0`, `x ↦ log (affineProd u v x)` is strictly concave on the points of `D` at
which every factor is positive.

Source: used for Theorem 2 of J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, Genome
Biology 21 (2020), 98, whose tumour-read factors (Eq. 39) are affine in the cancer allele
frequency. -/
theorem strictConcaveOn_log_affineProd [Fintype ι] {D : Set ℝ} (hD : Convex ℝ D) (u v : ι → ℝ)
    (j₀ : ι) (hv : v j₀ ≠ 0) :
    StrictConcaveOn ℝ (positivitySet u v D) (fun x => log (affineProd u v x)) := by
  classical
  have hS := convex_positivitySet hD u v
  have hrest : ConcaveOn ℝ (positivitySet u v D)
      (fun x => ∑ j ∈ Finset.univ.erase j₀, log (u j + v j * x)) := by
    rw [← neg_convexOn_iff]
    have := MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum hS
      (g := fun j x => -log (u j + v j * x)) (Finset.univ.erase j₀) fun j _ =>
        neg_convexOn_iff.2 (concaveOn_log_affine hS (u j) (v j) fun x hx => hx.2 j)
    convert this using 1
    funext x
    simp [Finset.sum_neg_distrib]
  have hstrict :=
    (strictConcaveOn_log_affine hS (u j₀) hv fun x hx => hx.2 j₀).add_concaveOn hrest
  refine hstrict.congr fun x hx => ?_
  rw [log_affineProd hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rfl

/-- **Multiplicative log-concavity.** If every factor `u j + v j * x` is nonnegative at `x` and at
`y`, then for `t ∈ [0, 1]`,
`affineProd u v x ^ (1 - t) * affineProd u v y ^ t ≤ affineProd u v ((1 - t) * x + t * y)`
(real powers, `0 ^ 0 = 1`). On a set where every factor is nonnegative this is the concavity of the
extended-valued logarithm of the product (`log 0 = -∞`), zeros included. -/
theorem affineProd_rpow_mul_rpow_le [Fintype ι] {u v : ι → ℝ} {x y : ℝ}
    (hx : ∀ j, 0 ≤ u j + v j * x) (hy : ∀ j, 0 ≤ u j + v j * y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    affineProd u v x ^ (1 - t) * affineProd u v y ^ t ≤ affineProd u v ((1 - t) * x + t * y) := by
  unfold affineProd
  rw [← Real.finsetProd_rpow _ _ (fun j _ => hx j),
    ← Real.finsetProd_rpow _ _ (fun j _ => hy j), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => by
      have := hx j
      have := hy j
      positivity) fun j _ => ?_
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht1) ht0 (hx j)
    (hy j) (by ring)
  calc (u j + v j * x) ^ (1 - t) * (u j + v j * y) ^ t
      ≤ (1 - t) * (u j + v j * x) + t * (u j + v j * y) := h
    _ = u j + v j * ((1 - t) * x + t * y) := by ring

/-- The product of affine functions is continuous. -/
theorem continuous_affineProd [Fintype ι] (u v : ι → ℝ) : Continuous (affineProd u v) := by
  unfold affineProd
  fun_prop

/-- **Every maximizer is a point of positivity.** If every factor is nonnegative on `D`, some point
of `D` makes every factor positive, and `x` maximizes `affineProd u v` over `D`, then every factor
is positive at `x`. -/
theorem mem_positivitySet_of_isMaxOn [Fintype ι] {D : Set ℝ} {u v : ι → ℝ}
    (hnn : ∀ x ∈ D, ∀ j, 0 ≤ u j + v j * x) (hne : (positivitySet u v D).Nonempty) {x : ℝ}
    (hxD : x ∈ D) (hmax : IsMaxOn (affineProd u v) D x) : x ∈ positivitySet u v D := by
  obtain ⟨z, hz⟩ := hne
  have hzpos := affineProd_pos hz
  have hxpos : 0 < affineProd u v x := hzpos.trans_le (hmax hz.1)
  refine ⟨hxD, fun j => (hnn x hxD j).lt_of_ne fun h => hxpos.ne' ?_⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) h.symm

/-- **Unique maximizer.** On a compact interval `[a, b]` on which every factor `u j + v j * x` is
nonnegative, suppose some point of `[a, b]` makes every factor positive and some slope `v j₀` is
nonzero. Then `affineProd u v` has exactly one maximizer on `[a, b]`; by
`mem_positivitySet_of_isMaxOn` it is a point of positivity.

Source: used for Theorem 2 of J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, Genome
Biology 21 (2020), 98 (unique maximum-likelihood estimate of the cancer allele frequency). -/
theorem existsUnique_isMaxOn_affineProd [Fintype ι] {a b : ℝ} {u v : ι → ℝ}
    (hnn : ∀ x ∈ Icc a b, ∀ j, 0 ≤ u j + v j * x) (hne : (positivitySet u v (Icc a b)).Nonempty)
    (j₀ : ι) (hv : v j₀ ≠ 0) : ∃! x, x ∈ Icc a b ∧ IsMaxOn (affineProd u v) (Icc a b) x := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (hne.mono (Set.sep_subset _ _))
    (continuous_affineProd u v).continuousOn
  refine ⟨x, ⟨hx, hmax⟩, fun y ⟨hy, hymax⟩ => ?_⟩
  have hxP := mem_positivitySet_of_isMaxOn hnn hne hx hmax
  have hyP := mem_positivitySet_of_isMaxOn hnn hne hy hymax
  have hlog : ∀ {w}, w ∈ Icc a b → IsMaxOn (affineProd u v) (Icc a b) w →
      IsMaxOn (fun z => log (affineProd u v z)) (positivitySet u v (Icc a b)) w :=
    fun _ hw => fun z hz => Real.log_le_log (affineProd_pos hz) (hw hz.1)
  exact (strictConcaveOn_log_affineProd (convex_Icc a b) u v j₀ hv).eq_of_isMaxOn
    (hlog hy hymax) (hlog hx hmax) hyP hxP

end MathlibExt.Analysis.Convex.AffineProductLogConcave
