/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.OperationsResearch.Inventory.SetupCostInventoryModel
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reorder-point and order-up-to policies with setup costs

The stock is signed, unmet demand is backlogged, and an order arrives before the next demand.
A fixed charge applies only to a strictly positive order. The action is the post-order level,
not the order quantity. The analytic step uses the asymmetric, ordered version of K-convexity.

## References

- J. Le Ny, *Dynamic programming*, lecture 3, "Inventory control", Polytechnique Montréal
  (2009), §3.1 for the model, and §3.3, Definition 3.3.1 and Lemmas 3.3.2–3.3.5 for ordered
  K-convexity and the threshold argument.
- D. Russo, *Dynamic Optimization* course notes, "Inventory control", Columbia University, §2
  for Scarf's K-convexity argument and the multiperiod Bellman induction.
-/

@[expose] public noncomputable section

namespace Domains.OperationsResearch.Inventory

open Filter MeasureTheory Set
open scoped Topology

/-- For `x ≤ y` and `0 ≤ t ≤ 1`, the value at `(1 - t) * x + t * y` is at most
`(1 - t) * f x + t * (f y + K)`. The fixed allowance is on the upper endpoint only. -/
def IsKConvex (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y t : ℝ⦄, x ≤ y → 0 ≤ t → t ≤ 1 →
    f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * (f y + K)

/-- The function tends to positive infinity at both ends of the real line. -/
def IsTwoSidedCoercive (f : ℝ → ℝ) : Prop :=
  Tendsto f atBot atTop ∧ Tendsto f atTop atTop

private lemma IsKConvex.segment_le {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f)
    {x z y : ℝ} (hx : x ≤ z) (hy : z ≤ y) : f z ≤ max (f x) (f y + K) := by
  obtain he | hxy := (hx.trans hy).eq_or_lt
  · have hz : z = x := le_antisymm (hy.trans_eq he.symm) hx
    exact hz ▸ le_max_left _ _
  · let t := (z - x) / (y - x)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hxy).le
    have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hxy)).2 (by linarith)
    have htz : t * (y - x) = z - x := by dsimp [t]; field_simp
    have heq : (1 - t) * x + t * y = z := by linear_combination htz
    have hh := hf hxy.le ht hu
    rw [heq] at hh
    calc
      f z ≤ (1 - t) * f x + t * (f y + K) := hh
      _ ≤ (1 - t) * max (f x) (f y + K) + t * max (f x) (f y + K) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = _ := by ring

private lemma exists_minimum {f : ℝ → ℝ} (hc : Continuous f) (hg : IsTwoSidedCoercive f) :
    ∃ S, ∀ y, f S ≤ f y := by
  obtain ⟨l, hl⟩ := eventually_atBot.1 (hg.1.eventually (eventually_ge_atTop (f 0)))
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hg.2.eventually (eventually_ge_atTop (f 0)))
  have h0 : (0 : ℝ) ∈ Icc (min l 0) (max r 0) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨S, _, hS⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hc.continuousOn
  refine ⟨S, fun y ↦ ?_⟩
  by_cases hy : y ∈ Icc (min l 0) (max r 0)
  · exact hS hy
  · apply (hS h0).trans
    rw [mem_Icc, not_and_or] at hy
    rcases hy with hy | hy
    · exact hl _ ((lt_of_not_ge hy).le.trans (min_le_left _ _))
    · exact hr _ ((le_max_left _ _).trans (lt_of_not_ge hy).le)

private lemma exists_reorderPoint {K S : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hc : Continuous f)
    (hg : IsTwoSidedCoercive f) :
    ∃ s, IsLeast {x | x ≤ S ∧ f x = K + f S} s ∧ ∀ x < s, K + f S < f x := by
  let T := K + f S
  have ha : ∀ᶠ x : ℝ in atBot, T < f x := hg.1.eventually (eventually_gt_atTop T)
  obtain ⟨l, hl⟩ := eventually_atBot.1 ha
  have getLevel (x : ℝ) (hx : x ≤ S) (hfx : f x ≤ T) :
      ∃ z ∈ Icc l x, f z = T := by
    have hlx : l ≤ x := le_of_not_ge fun hx' ↦ (not_lt_of_ge hfx) (hl x hx')
    exact intermediate_value_Icc' hlx hc.continuousOn ⟨hfx, (hl l le_rfl).le⟩
  obtain ⟨z, hz, hzT⟩ := getLevel S le_rfl (by dsimp [T]; linarith)
  let a : Set ℝ := {x | x ≤ S ∧ f x = T}
  have aSub : a ⊆ Icc l S := by
    intro x hx
    exact ⟨le_of_not_ge (fun h ↦ (hl x h).ne' hx.2), hx.1⟩
  have haClosed : IsClosed a := isClosed_Iic.inter (isClosed_eq hc continuous_const)
  have hcompact : IsCompact a := isCompact_Icc.of_isClosed_subset haClosed aSub
  obtain ⟨s, hs⟩ := hcompact.exists_isLeast ⟨z, hz.2, hzT⟩
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  by_contra! hh
  obtain ⟨v, hv, hvT⟩ := getLevel x (hx.le.trans hs.1.1) hh
  exact hx.not_ge ((hs.2 (show v ∈ a from ⟨hv.2.trans (hx.le.trans hs.1.1), hvT⟩)).trans hv.2)

private lemma orderUpTo_ge {s S : ℝ} (hs : s ≤ S) (x : ℝ) : x ≤ orderUpTo s S x := by
  unfold orderUpTo
  split <;> rename_i h
  · exact h.le.trans hs
  · exact le_rfl

private lemma optimal_adjusted {K s S : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf : IsKConvex K f) (hS : ∀ y, f S ≤ f y) (hs : s ≤ S) (hfs : f s = K + f S)
    (hlt : ∀ x < s, K + f S < f x) (x : ℝ) :
    adjustedActionCost K f x (orderUpTo s S x) = adjustedValue K f x ∧
      adjustedValue K f x = if x < s then K + f S else f x := by
  let A : Set ℝ := (fun y ↦ K + f y) '' Ioi x
  have hA : A.Nonempty := (nonempty_Ioi (a := x)).image _
  have hbound : ∀ r ∈ A, K + f S ≤ r := by
    rintro r ⟨y, _, rfl⟩
    linarith [hS y]
  have bA : BddBelow A := ⟨K + f S, hbound⟩
  have hlow : K + f S ≤ sInf A := le_csInf hA hbound
  by_cases hx : x < s
  · have hxs : x < S := hx.trans_le hs
    have hInf : sInf A = K + f S := le_antisymm (csInf_le bA ⟨S, hxs, rfl⟩) hlow
    have hv : adjustedValue K f x = K + f S := by
      change min (f x) (sInf A) = _
      rw [hInf, min_eq_right (hlt x hx).le]
    simp [orderUpTo, adjustedActionCost, hx, hxs, hv]
  · have hx' : s ≤ x := le_of_not_gt hx
    have hy : f x ≤ sInf A := by
      apply le_csInf hA
      rintro r ⟨y, hxy, rfl⟩
      by_cases h : x ≤ S
      · exact (hf.segment_le hx' h).trans (max_le (by linarith [hS y]) (by linarith [hS y]))
      · exact (hf.segment_le (le_of_not_ge h) hxy.le).trans
          (max_le (by linarith [hS y]) (by linarith))
    have hv : adjustedValue K f x = f x := min_eq_left hy
    simp [orderUpTo, adjustedActionCost, hx, hv]

private lemma fillBelow_kConvex {K s S : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf : IsKConvex K f)
    (hS : ∀ y, f S ≤ f y) (hs : s ≤ S) (hfs : f s = K + f S) :
    IsKConvex K (fun x ↦ if x < s then K + f S else f x) := by
  intro x y t hxy ht htu
  let z := (1 - t) * x + t * y
  change (if z < s then K + f S else f z) ≤
    (1 - t) * (if x < s then K + f S else f x) + t * ((if y < s then K + f S else f y) + K)
  have hxt : x ≤ z := by dsimp [z]; nlinarith [mul_nonneg ht (sub_nonneg.mpr hxy)]
  have hty : z ≤ y := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxy)]
  by_cases hx : x < s
  · rw [ite_eq_left hx]
    have hyA : K + f S ≤ (if y < s then K + f S else f y) + K := by
      split <;> linarith [hS y]
    have hA : K + f S ≤ (1 - t) * (K + f S) +
        t * ((if y < s then K + f S else f y) + K) := by
      nlinarith [mul_le_mul_of_nonneg_left hyA ht]
    by_cases hz : z < s
    · rwa [ite_eq_left hz]
    rw [ite_eq_right hz]
    have hsz : s ≤ z := le_of_not_gt hz
    by_cases hzS : z ≤ S
    · exact ((hf.segment_le hsz hzS).trans (max_le hfs.le (by linarith))).trans hA
    · have hSy : S < y := (lt_of_not_ge hzS).trans_le hty
      have hy : ¬ y < s := not_lt_of_ge (hsz.trans hty)
      rw [ite_eq_right hy]
      let u := (z - S) / (y - S)
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (le_of_not_ge hzS)) (sub_pos.mpr hSy).le
      have hut : u ≤ t := by
        apply (div_le_iff₀ (sub_pos.mpr hSy)).2
        have hxS : x ≤ S := hx.le.trans hs
        dsimp [z]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htu) (sub_nonpos.mpr hxS)]
      have huz : u * (y - S) = z - S := by dsimp [u]; field_simp
      have heq : (1 - u) * S + u * y = z := by linear_combination huz
      have hh := hf hSy.le hu (hut.trans htu)
      rw [heq] at hh
      calc
        f z ≤ (1 - u) * f S + u * (f y + K) := hh
        _ ≤ (1 - t) * f S + t * (f y + K) := by
          have hgap : 0 ≤ f y + K - f S := by linarith [hS y]
          nlinarith [mul_nonneg (sub_nonneg.mpr hut) hgap]
        _ ≤ (1 - t) * (K + f S) + t * (f y + K) := by
          gcongr
          linarith
  · have hsx : s ≤ x := le_of_not_gt hx
    rw [ite_eq_right hx, ite_eq_right (not_lt_of_ge (hsx.trans hxt)),
      ite_eq_right (not_lt_of_ge (hsx.trans hxy))]
    exact hf hxy ht htu

private lemma regular_adjusted {K s S : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf : IsKConvex K f)
    (hc : Continuous f) (hS : ∀ y, f S ≤ f y) (hs : s ≤ S) (hfs : f s = K + f S)
    (hlt : ∀ x < s, K + f S < f x) :
    Continuous (adjustedValue K f) ∧ IsKConvex K (adjustedValue K f) := by
  have he : adjustedValue K f = fun x ↦ if x < s then K + f S else f x :=
    funext fun x ↦ (optimal_adjusted hK hf hS hs hfs hlt x).2
  rw [he]
  refine ⟨continuous_const.if ?_ hc, fillBelow_kConvex hK hf hS hs hfs⟩
  intro a ha
  change a ∈ frontier (Iio s) at ha
  rw [frontier_Iio, mem_singleton_iff] at ha
  subst a
  exact hfs.symm

/-- An order policy and its two thresholds for the real-valued one-stage Bellman step.
`S` globally minimizes `f`; `s` is the first left point attaining `K + f S`. The policy
is feasible, achieves the value at every stock, and has no cheaper admissible competitor.
At `s < S` ordering to `S` also achieves the value. If `K = 0` and `S` is the least
minimizer, then `s = S`. -/
structure IsOptimalSS (K : ℝ) (f : ℝ → ℝ) (s S : ℝ) : Prop where
  minimum (y : ℝ) : f S ≤ f y
  reorderPoint : IsLeast {x | x ≤ S ∧ f x = K + f S} s
  feasible (x : ℝ) : x ≤ orderUpTo s S x
  attains (x : ℝ) : adjustedActionCost K f x (orderUpTo s S x) = adjustedValue K f x
  lowerBound (x y : ℝ) : x ≤ y → adjustedValue K f x ≤ adjustedActionCost K f x y
  tie : s < S → adjustedActionCost K f s S = adjustedValue K f s
  base_stock : K = 0 → IsLeast {x | ∀ y, f x ≤ f y} S → s = S

private lemma optimalSS_of_minimum {K S : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf : IsKConvex K f)
    (hc : Continuous f) (hg : IsTwoSidedCoercive f) (hS : ∀ y, f S ≤ f y) :
    ∃ s, IsOptimalSS K f s S ∧ Continuous (adjustedValue K f) ∧
      IsKConvex K (adjustedValue K f) := by
  obtain ⟨s, hs, hlt⟩ := exists_reorderPoint (S := S) hK hc hg
  have hfs : f s = K + f S := hs.1.2
  have hsS : s ≤ S := hs.1.1
  have he x := optimal_adjusted hK hf hS hsS hfs hlt x
  refine ⟨s, ⟨hS, hs, orderUpTo_ge hsS, fun x ↦ (he x).1, ?_, ?_, ?_⟩,
    regular_adjusted hK hf hc hS hsS hfs hlt⟩
  · intro x y _
    by_cases hxy : x < y
    · rw [adjustedActionCost, ite_eq_left hxy]
      have hb : BddBelow ((fun w ↦ K + f w) '' Ioi x) := by
        refine ⟨K + f S, ?_⟩
        rintro _ ⟨w, _, rfl⟩
        linarith [hS w]
      exact (min_le_right _ _).trans (csInf_le hb ⟨y, hxy, rfl⟩)
    · rw [adjustedActionCost, ite_eq_right hxy]
      exact min_le_left _ _
  · intro h
    rw [(he s).2, ite_eq_right (lt_irrefl s), adjustedActionCost, ite_eq_left h, hfs]
  · intro hk hmin
    apply le_antisymm hsS
    apply hmin.2
    intro y
    rw [hfs, hk, zero_add]
    exact hS y

private lemma exists_least_minimum {f : ℝ → ℝ} (hc : Continuous f) (hg : IsTwoSidedCoercive f) :
    ∃ S, IsLeast {x | ∀ y, f x ≤ f y} S := by
  obtain ⟨S, hS⟩ := exists_minimum hc hg
  obtain ⟨s, hs, _⟩ := exists_reorderPoint (K := 0) (S := S) le_rfl hc hg
  have hfs : f s = f S := by simpa using hs.1.2
  refine ⟨s, ⟨fun y ↦ hfs.le.trans (hS y), ?_⟩⟩
  intro y hy
  by_cases hyS : y ≤ S
  · exact hs.2 ⟨hyS, by rw [zero_add]; exact le_antisymm (hy S) (hS y)⟩
  · exact hs.1.1.trans (le_of_not_ge hyS)

private lemma convexOn_max_linear (a : ℝ) : ConvexOn ℝ univ (fun x ↦ max 0 (a * x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq _
  simp only [smul_eq_mul]
  apply max_le
  · exact add_nonneg (mul_nonneg hp (le_max_left _ _)) (mul_nonneg hq (le_max_left _ _))
  · calc
      a * (p * x + q * y) = p * (a * x) + q * (a * y) := by ring
      _ ≤ p * max 0 (a * x) + q * max 0 (a * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)

private lemma convex_periodCost {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    ConvexOn ℝ univ (periodCost b h) := by
  change ConvexOn ℝ univ
    ((fun x : ℝ ↦ b * max 0 (-x)) + (fun x : ℝ ↦ h * max 0 x))
  simpa only [smul_eq_mul, neg_one_mul, one_mul] using
    (((convexOn_max_linear (-1)).smul hb).add ((convexOn_max_linear 1).smul hh))

private lemma continuous_periodCost (b h : ℝ) : Continuous (periodCost b h) := by
  unfold periodCost
  fun_prop

private lemma periodCost_nonneg {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (x : ℝ) :
    0 ≤ periodCost b h x := by
  exact add_nonneg (mul_nonneg hb (le_max_left _ _)) (mul_nonneg hh (le_max_left _ _))

private lemma IsKConvex.of_convexOn {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf : ConvexOn ℝ univ f) : IsKConvex K f := by
  intro x y t _ ht hu
  have h := hf.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  exact h.trans (by nlinarith [mul_nonneg ht hK])

private lemma IsKConvex.add_linear {K a : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) :
    IsKConvex K (fun x ↦ a * x + f x) := by
  intro x y t hxy ht hu
  dsimp only
  nlinarith only [hf hxy ht hu]

private lemma IsKConvex.add_convex {K : ℝ} {f g : ℝ → ℝ} (hf : IsKConvex K f)
    (hg : ConvexOn ℝ univ g) : IsKConvex K (fun x ↦ g x + f x) := by
  intro x y t hxy ht hu
  have h := hg.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  dsimp only
  nlinarith only [h, hf hxy ht hu]

private lemma abs_sub_bound (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le x (-y))

private lemma norm_bound_on_Icc {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ x, |x| ≤ R → ‖f x‖ ≤ C := by
  have hne : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, hR⟩⟩
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm.continuousOn
  exact ⟨‖f z‖, fun x hx ↦ hz (abs_le.mp hx)⟩

private lemma integrable_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ᵐ w ∂μ, |w| ≤ M) (x : ℝ) :
    Integrable (fun w ↦ f (x - w)) μ := by
  obtain ⟨C, hC⟩ := norm_bound_on_Icc hf (R := |x| + |M|) (by positivity)
  refine (integrable_const C).mono'
    (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [hM] with w hw
  exact hC _ ((abs_sub_bound x w).trans (add_le_add_right (hw.trans (le_abs_self M)) _))

private lemma continuous_expectedCost {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ᵐ w ∂μ, |w| ≤ M) :
    Continuous (expectedCost μ f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC⟩ := norm_bound_on_Icc hf (R := |x| + 1 + |M|) (by positivity)
  apply continuousAt_of_dominated (bound := fun _ ↦ C)
  · exact Eventually.of_forall fun y ↦
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Metric.eventually_nhds_iff.2 ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    filter_upwards [hM] with w hw
    have hy' : |y| ≤ |x| + 1 := by
      have e : y = x + (y - x) := by ring
      calc
        |y| = |x + (y - x)| := congrArg abs e
        _ ≤ |x| + |y - x| := abs_add_le _ _
        _ ≤ |x| + 1 := add_le_add_right (by simpa only [Real.dist_eq] using hy.le) _
    exact hC _ ((abs_sub_bound y w).trans (add_le_add hy' (hw.trans (le_abs_self M))))
  · exact integrable_const C
  · exact ae_of_all μ fun w ↦ (hf.comp (continuous_id.sub continuous_const)).continuousAt

private lemma expectedCost_kConvex {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K M : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) (hc : Continuous f)
    (hM : ∀ᵐ w ∂μ, |w| ≤ M) : IsKConvex K (expectedCost μ f) := by
  intro x y t hxy ht hu
  have hi := integrable_shift hc hM
  have hYi : Integrable (fun w ↦ f (y - w) + K) μ := (hi y).add (integrable_const K)
  unfold expectedCost
  calc
    (∫ w, f ((1 - t) * x + t * y - w) ∂μ) ≤
        ∫ w, (1 - t) * f (x - w) + t * (f (y - w) + K) ∂μ := by
      refine integral_mono (hi _) ((hi x).const_mul _ |>.add (hYi.const_mul _)) fun w ↦ ?_
      have e : (1 - t) * x + t * y - w = (1 - t) * (x - w) + t * (y - w) := by ring
      rw [e]
      exact hf (sub_le_sub_right hxy w) ht hu
    _ = _ := by
      rw [integral_add ((hi x).const_mul _) (hYi.const_mul _), integral_const_mul,
        integral_const_mul, integral_add (hi y) (integrable_const K)]
      simp

private lemma postOrderCost_coercive {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b h c M : ℝ} {J : ℝ → ℝ} (hc : 0 ≤ c) (hb : c < b) (hh : 0 ≤ h) (hch : 0 < c + h)
    (hM : ∀ᵐ w ∂μ, |w| ≤ M) (hJ : ∀ x, 0 ≤ J x) :
    IsTwoSidedCoercive (postOrderCost μ b h c J) := by
  have hb0 : 0 ≤ b := hc.trans hb.le
  have hμ : μ.real univ = 1 := by simp [measureReal_def]
  have hnonneg (x : ℝ) : 0 ≤ expectedCost μ J x := integral_nonneg fun w ↦ hJ (x - w)
  have iL := integrable_shift (continuous_periodCost b h) hM
  have hleft (y : ℝ) : (c - b) * y - b * M ≤ postOrderCost μ b h c J y := by
    have hle (w : ℝ) (hw : |w| ≤ M) : b * (-y - M) ≤ periodCost b h (y - w) := by
      have hterm := mul_le_mul_of_nonneg_left (le_max_right 0 (-(y - w))) hb0
      have hn := mul_nonneg hh (le_max_left 0 (y - w))
      have hw' := mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hb0
      unfold periodCost
      linarith
    have hL := integral_mono_ae (integrable_const (b * (-y - M))) (iL y) (hM.mono hle)
    simp only [integral_const, hμ, one_smul] at hL
    simp only [postOrderCost, expectedCost] at *
    linarith [hnonneg y]
  have hright (y : ℝ) : (c + h) * y - h * M ≤ postOrderCost μ b h c J y := by
    have hle (w : ℝ) (hw : |w| ≤ M) : h * (y - M) ≤ periodCost b h (y - w) := by
      have hterm := mul_le_mul_of_nonneg_left (le_max_right 0 (y - w)) hh
      have hn := mul_nonneg hb0 (le_max_left 0 (-(y - w)))
      have hw' := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hh
      unfold periodCost
      linarith
    have hL := integral_mono_ae (integrable_const (h * (y - M))) (iL y) (hM.mono hle)
    simp only [integral_const, hμ, one_smul] at hL
    simp only [postOrderCost, expectedCost] at *
    linarith [hnonneg y]
  constructor <;> rw [tendsto_atTop]
  · intro m
    refine eventually_atBot.2 ⟨-(m + b * M) / (b - c), fun x hx ↦ ?_⟩
    apply (show m ≤ (c - b) * x - b * M from ?_).trans (hleft x)
    have h := (le_div_iff₀ (sub_pos.mpr hb)).1 hx
    linarith
  · intro m
    refine eventually_atTop.2 ⟨(m + h * M) / (c + h), fun x hx ↦ ?_⟩
    apply (show m ≤ (c + h) * x - h * M from ?_).trans (hright x)
    have h := (div_le_iff₀ hch).1 hx
    linarith

private lemma regular_postOrderCost {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b h K c M : ℝ} {J : ℝ → ℝ} (hc : 0 ≤ c) (hb : c < b) (hh : 0 ≤ h) (hch : 0 < c + h)
    (hM : ∀ᵐ w ∂μ, |w| ≤ M) (hJc : Continuous J) (hJk : IsKConvex K J) (hJ : ∀ x, 0 ≤ J x) :
    Continuous (postOrderCost μ b h c J) ∧ IsKConvex K (postOrderCost μ b h c J) ∧
      IsTwoSidedCoercive (postOrderCost μ b h c J) := by
  have hL := continuous_periodCost b h
  refine ⟨((continuous_const.mul continuous_id).add (continuous_expectedCost hL hM)).add
    (continuous_expectedCost hJc hM), ?_, postOrderCost_coercive hc hb hh hch hM hJ⟩
  have e (x : ℝ) : postOrderCost μ b h c J x =
      c * x + expectedCost μ (fun z ↦ periodCost b h z + J z) x := by
    simp only [postOrderCost, expectedCost, integral_add (integrable_shift hL hM x)
      (integrable_shift hJc hM x), add_assoc]
  simp only [show postOrderCost μ b h c J = _ from funext e]
  exact (expectedCost_kConvex (hJk.add_convex (convex_periodCost (hc.trans hb.le) hh))
    (hL.add hJc) hM).add_linear

private lemma regular_value {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b h K c M : ℝ} {terminal : ℝ → ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : c < b) (hh : 0 ≤ h)
    (hch : 0 < c + h) (hM : ∀ᵐ w ∂μ, |w| ≤ M) (ht : ConvexOn ℝ univ terminal)
    (ht0 : ∀ x, 0 ≤ terminal x) (n : ℕ) :
    let J := value μ b h K c terminal n
    Continuous J ∧ IsKConvex K J ∧ ∀ x, 0 ≤ J x := by
  induction n with
  | zero => exact ⟨ht.locallyLipschitz.continuous, IsKConvex.of_convexOn hK ht, ht0⟩
  | succ n ih =>
    let J := value μ b h K c terminal n
    let G := postOrderCost μ b h c J
    obtain ⟨hJc, hJk, hJ0⟩ := ih
    obtain ⟨hGc, hGk, hGg⟩ := regular_postOrderCost hc hb hh hch hM hJc hJk hJ0
    obtain ⟨S, hS⟩ := exists_minimum hGc hGg
    obtain ⟨s, hOpt, hVc, hVk⟩ := optimalSS_of_minimum hK hGk hGc hGg hS
    change Continuous (fun x ↦ adjustedValue K G x - c * x) ∧
      IsKConvex K (fun x ↦ adjustedValue K G x - c * x) ∧ ∀ x, 0 ≤ adjustedValue K G x - c * x
    refine ⟨hVc.sub (continuous_const.mul continuous_id), ?_, fun x ↦ ?_⟩
    · intro x y t hxy ht htu
      dsimp only
      nlinarith only [hVk hxy ht htu]
    · let y := orderUpTo s S x
      have hxy : x ≤ y := hOpt.feasible x
      have he := hOpt.attains x
      have hle (z : ℝ) : c * z ≤ G z := by
        have hL : 0 ≤ expectedCost μ (periodCost b h) z :=
          integral_nonneg fun w ↦ periodCost_nonneg (hc.trans hb.le) hh (z - w)
        have hJ : 0 ≤ expectedCost μ J z := integral_nonneg fun w ↦ hJ0 (z - w)
        change c * z ≤ c * z + expectedCost μ (periodCost b h) z + expectedCost μ J z
        linarith
      rw [← he, adjustedActionCost]
      change 0 ≤ (if x < y then K + G y else G x) - c * x
      split <;> linarith [hle x, hle y, mul_le_mul_of_nonneg_left hxy hc]

/-- Finite-horizon reorder-point optimality with signed stock, immediate replenishment and
backlogging. The fixed setup charge `K` applies only to positive orders; the unit purchase
cost is `c`, backlog rate `b` and holding rate `h`. Assume `0 ≤ K`, `0 ≤ c`, `0 ≤ h`,
`c < b`, and `0 < c + h`. The common demand law `μ` is a probability measure supported
almost surely on `[-M, M]`; demands are independent of past stock and actions as represented
by the same expectation at each Bellman step. The terminal cost is convex and nonnegative.
With `n + 1` periods remaining, the post-order cost `G` is continuous, K-convex and coercive
at both ends. It has a least minimizer. For every minimizer `S`, the least `s ≤ S` with
`G s = K + G S` gives an optimal policy: order to `S` below `s` and keep the current stock
at or above `s`. Both actions minimize the cost at `s` when `s < S`. If `K = 0` and `S`
is the least minimizer, the policy is base stock with `s = S`. -/
lemma finiteHorizon_optimalSS {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b h K c M : ℝ} {terminal : ℝ → ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : c < b) (hh : 0 ≤ h)
    (hch : 0 < c + h) (hM : ∀ᵐ w ∂μ, |w| ≤ M) (ht : ConvexOn ℝ univ terminal)
    (ht0 : ∀ x, 0 ≤ terminal x) (n : ℕ) :
    let G := postOrderCost μ b h c (value μ b h K c terminal n)
    IsKConvex K G ∧ Continuous G ∧ IsTwoSidedCoercive G ∧
      (∃ S, IsLeast {x | ∀ y, G x ≤ G y} S) ∧
      ∀ S, (∀ y, G S ≤ G y) → ∃ s, IsOptimalSS K G s S := by
  dsimp only
  obtain ⟨hJc, hJk, hJ0⟩ := regular_value hK hc hb hh hch hM ht ht0 n
  obtain ⟨hGc, hGk, hGg⟩ := regular_postOrderCost hc hb hh hch hM hJc hJk hJ0
  refine ⟨hGk, hGc, hGg, exists_least_minimum hGc hGg, fun S hS ↦ ?_⟩
  obtain ⟨s, hOpt, _, _⟩ := optimalSS_of_minimum hK hGk hGc hGg hS
  exact ⟨s, hOpt⟩

end Domains.OperationsResearch.Inventory
