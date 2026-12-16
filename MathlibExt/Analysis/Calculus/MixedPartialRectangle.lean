/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mixed derivatives on rectangles

A mixed partial integrates to an alternating sum over the corners. Computing this sum in
both orders and comparing integrals on small squares gives equality of continuous mixed
partials, without requiring either pure second partial to exist.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282.
-/

public section

open Set Metric Filter MeasureTheory
open scoped Topology

namespace Real

variable {f p q u v : ℝ × ℝ → ℝ} {a b c d : ℝ}

private lemma integral_Icc_partial {g g' : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hc : ContinuousOn g' (Icc a b)) :
    ∫ x in Icc a b, g' x = g b - g a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable_of_Icc hab)
  simpa only [uIcc_of_le hab] using h

/-- **Corner formula for a mixed partial.** Let $R=[a,b]\times[c,d]$ with $a\le b$ and
$c\le d$. Suppose $f,p,u:\mathbb R^2\to\mathbb R$ satisfy $\partial_x f=p$ and
$\partial_y p=u$ at every point of $R$, and $p,u$ are continuous on $R$. Then the Lebesgue
integral of $u$ on $R$ is $f(b,d)-f(a,d)-(f(b,c)-f(a,c))$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem integral_mixedPartial_eq_corner_sub (hab : a ≤ b) (hcd : c ≤ d)
    (hp : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hu : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hcp : ContinuousOn p (Icc a b ×ˢ Icc c d)) (hcu : ContinuousOn u (Icc a b ×ˢ Icc c d)) :
    ∫ z in Icc a b ×ˢ Icc c d, u z = f (b, d) - f (a, d) - (f (b, c) - f (a, c)) := by
  have hs (y : ℝ) (hy : y ∈ Icc c d) : ContinuousOn (fun x ↦ p (x, y)) (Icc a b) :=
    hcp.comp (Continuous.prodMk_left y).continuousOn fun _ hx ↦ ⟨hx, hy⟩
  have edge (y : ℝ) (hy : y ∈ Icc c d) : ∫ x in Icc a b, p (x, y) = f (b, y) - f (a, y) :=
    integral_Icc_partial (g := fun x ↦ f (x, y)) hab (fun x hx ↦ hp (x, y) ⟨hx, hy⟩) (hs y hy)
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod u (hcu.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))]
  calc
    _ = ∫ x in Icc a b, (p (x, d) - p (x, c)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      apply integral_Icc_partial hcd (fun y hy ↦ hu (x, y) ⟨hx, hy⟩)
      exact hcu.comp (Continuous.prodMk_right x).continuousOn fun _ hy ↦ ⟨hx, hy⟩
    _ = _ := by
      rw [integral_sub ((hs d (right_mem_Icc.mpr hcd)).integrableOn_compact isCompact_Icc)
        ((hs c (left_mem_Icc.mpr hcd)).integrableOn_compact isCompact_Icc),
        edge d (right_mem_Icc.mpr hcd), edge c (left_mem_Icc.mpr hcd)]

/-- **Equal rectangle integrals for mixed partials.** On $R=[a,b]\times[c,d]$, where
$a\le b$ and $c\le d$, suppose $f:\mathbb R^2\to\mathbb R$ has first partials $p=\partial_x f$
and $q=\partial_y f$ and mixed partials $u=\partial_y p$ and $v=\partial_x q$ at every
point; all four are continuous on $R$. Then $\int_R u=\int_R v$ for planar Lebesgue measure.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem integral_mixedPartial_comm (hab : a ≤ b) (hcd : c ≤ d)
    (hp : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hq : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ f (z.1, y)) (q z) z.2)
    (hu : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hv : ∀ z ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun x ↦ q (x, z.2)) (v z) z.1)
    (hcp : ContinuousOn p (Icc a b ×ˢ Icc c d)) (hcq : ContinuousOn q (Icc a b ×ˢ Icc c d))
    (hcu : ContinuousOn u (Icc a b ×ˢ Icc c d)) (hcv : ContinuousOn v (Icc a b ×ˢ Icc c d)) :
    ∫ z in Icc a b ×ˢ Icc c d, u z = ∫ z in Icc a b ×ˢ Icc c d, v z := by
  have hswap : MapsTo Prod.swap (Icc c d ×ˢ Icc a b) (Icc a b ×ˢ Icc c d) :=
    fun _ hz ↦ ⟨hz.2, hz.1⟩
  have h := integral_mixedPartial_eq_corner_sub (f := f ∘ Prod.swap) (p := q ∘ Prod.swap)
    (u := v ∘ Prod.swap) hcd hab (fun z hz ↦ hq z.swap (hswap hz))
    (fun z hz ↦ hv z.swap (hswap hz)) (hcq.comp continuous_swap.continuousOn hswap)
    (hcv.comp continuous_swap.continuousOn hswap)
  rw [integral_mixedPartial_eq_corner_sub hab hcd hp hu hcp hcu,
    Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap (Icc a b) (Icc c d) v]
  change _ = ∫ z in Icc c d ×ˢ Icc a b, (v ∘ Prod.swap) z
  rw [h]
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  ring

private lemma not_lt_of_eq_square_integrals {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hcu : ContinuousOn u G) (hcv : ContinuousOn v G) (z : ℝ × ℝ) (hz : z ∈ G)
    (heq : ∀ r > 0, closedBall z r ⊆ G → ∫ w in closedBall z r, u w =
      ∫ w in closedBall z r, v w) : ¬ u z < v z := by
  intro hlt
  have hnear := (hcu.continuousAt (hG.mem_nhds hz)).eventually_lt
    (hcv.continuousAt (hG.mem_nhds hz)) hlt
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hG.mem_nhds hz) hnear)
  let K := closedBall z r
  have hKG : K ⊆ G := fun w hw ↦ (hsub hw).1
  have hpos (w : ℝ × ℝ) (hw : w ∈ K) : 0 < v w - u w := sub_pos.mpr (hsub hw).2
  have iu := (hcu.mono hKG).integrableOn_compact (μ := volume) (isCompact_closedBall z r)
  have iv := (hcv.mono hKG).integrableOn_compact (μ := volume) (isCompact_closedBall z r)
  have hnn : 0 ≤ᵐ[volume.restrict K] fun w ↦ v w - u w :=
    (ae_restrict_mem measurableSet_closedBall).mono fun w hw ↦ (hpos w hw).le
  have hI : 0 < ∫ w in K, (v w - u w) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnn (iv.sub iu)).2
    rw [Set.inter_eq_self_of_subset_right (fun w hw ↦ (hpos w hw).ne')]
    exact measure_closedBall_pos volume z hr
  rw [integral_sub iv iu, ← heq r hr hKG, sub_self] at hI
  exact lt_irrefl _ hI

/-- **Commutation of continuous mixed partials on an open plane set.** Let $G$ be open in
$\mathbb R^2$. Suppose $f:\mathbb R^2\to\mathbb R$ has first partials $p=\partial_x f$ and
$q=\partial_y f$ on $G$, and that $u=\partial_y p$ and $v=\partial_x q$ exist there. If
$p,q,u,v$ are continuous on $G$, then $u=v$ on $G$.

Source: proved here without assuming that the pure second partials exist. For the $C^2$ case,
and the remark that only the two mixed partials need be continuous, see Jiří Lebl, *Basic
Analysis II*, v6.3, Proposition 8.6.2, p. 60, and the remark after its proof, p. 62.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem mixedPartial_comm_of_continuousOn {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hp : ∀ z ∈ G, HasDerivAt (fun x ↦ f (x, z.2)) (p z) z.1)
    (hq : ∀ z ∈ G, HasDerivAt (fun y ↦ f (z.1, y)) (q z) z.2)
    (hu : ∀ z ∈ G, HasDerivAt (fun y ↦ p (z.1, y)) (u z) z.2)
    (hv : ∀ z ∈ G, HasDerivAt (fun x ↦ q (x, z.2)) (v z) z.1)
    (hcp : ContinuousOn p G) (hcq : ContinuousOn q G)
    (hcu : ContinuousOn u G) (hcv : ContinuousOn v G) : EqOn u v G := by
  intro z hz
  have h (r : ℝ) (hr : 0 < r) (hsub : closedBall z r ⊆ G) :
      ∫ w in closedBall z r, u w = ∫ w in closedBall z r, v w := by
    rw [← closedBall_prod_same z.1 z.2 r, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc] at hsub ⊢
    exact integral_mixedPartial_comm (by linarith) (by linarith) (fun w hw ↦ hp w (hsub hw))
      (fun w hw ↦ hq w (hsub hw)) (fun w hw ↦ hu w (hsub hw)) (fun w hw ↦ hv w (hsub hw))
      (hcp.mono hsub) (hcq.mono hsub) (hcu.mono hsub) (hcv.mono hsub)
  apply le_antisymm
  · exact le_of_not_gt (not_lt_of_eq_square_integrals hG hcv hcu z hz
      fun r hr hs ↦ (h r hr hs).symm)
  · exact le_of_not_gt (not_lt_of_eq_square_integrals hG hcu hcv z hz h)

end Real
