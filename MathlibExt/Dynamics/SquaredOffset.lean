/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Derivatives of a scalar equilibrium equation with a squared offset

Eliminating a variable that enters quadratically can give a scalar equation
`f x - (g x + d)² = 0`. At a zero of `g` the third state derivative detects
cubic contact, while the mixed derivative measures the effect of the offset.
-/

@[expose] public section

namespace SquaredOffset

/-- Let `f, g : ℝ → ℝ` be three times continuously differentiable at `a`, with `g a = 0`.
For `F(x,d) = f(x) - (g(x) + d)²`, the first three state derivatives at `(a,0)` are
`f′`, `f″ - 2(g′)²`, and `f‴ - 6g′g″`, respectively (all evaluated at `a`). The offset
and mixed derivatives there are `F_d = 0` and `F_xd = -2g′`.

Sources: Derived here by the Leibniz rule for the square; compare A. Franci, G. Drion and
R. Sepulchre, *An organizing center in a planar model of neuronal excitability*, §3,
Eqs. (4)–(8), https://doi.org/10.1137/120875016. -/
theorem derivatives_at_zero {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 3 f a) (hg : ContDiffAt ℝ 3 g a) (hga : g a = 0) :
    let F := fun (d x : ℝ) => f x - (g x + d) ^ 2
    deriv (F 0) a = deriv f a ∧
      iteratedDeriv 2 (F 0) a = iteratedDeriv 2 f a - 2 * deriv g a ^ 2 ∧
      iteratedDeriv 3 (F 0) a = iteratedDeriv 3 f a - 6 * deriv g a * iteratedDeriv 2 g a ∧
      deriv (fun d => F d a) 0 = 0 ∧
      deriv (fun x => deriv (fun d => F d x) 0) a = -2 * deriv g a := by
  dsimp only
  have h (m : ℕ) (hm : m ≤ 3) :
      iteratedDeriv m (fun x => f x - (g x + 0) ^ 2) a = iteratedDeriv m f a -
        ∑ i ∈ Finset.range (m + 1),
          m.choose i * iteratedDeriv i g a * iteratedDeriv (m - i) g a := by
    have hf' : ContDiffAt ℝ m f a := hf.of_le (by exact_mod_cast hm)
    have hg' : ContDiffAt ℝ m g a := hg.of_le (by exact_mod_cast hm)
    simp only [add_zero, pow_two]
    rw [iteratedDeriv_fun_sub hf' (hg'.mul hg'), iteratedDeriv_fun_mul hg' hg']
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose, hga] at h₁ h₂ h₃
  have hd (x : ℝ) : deriv (fun d => f x - (g x + d) ^ 2) 0 = -2 * g x := by
    have D := ((((hasDerivAt_id (0 : ℝ)).const_add (g x)).pow 2).const_sub (f x)).deriv
    exact D.trans (by dsimp; ring)
  have hg' := (hg.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨by simpa using h₁, ?_, ?_, (hd a).trans (by rw [hga, mul_zero]), ?_⟩
  · simpa only [add_zero] using h₂.trans (by ring)
  · simpa only [add_zero] using h₃.trans (by ring)
  · simp_rw [hd]
    exact (hg'.const_mul (-2)).deriv

end SquaredOffset

open Set Filter Topology

namespace Real

private theorem count_crossing_branches {p q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hp : ContinuousOn p (Icc (-r) r)) (hq : ContinuousOn q (Icc (-r) r))
    (p₀ : p 0 = 0) (q₀ : q 0 = 0) (hL : StrictMonoOn p (Icc (-r) 0))
    (hR : StrictAntiOn p (Icc 0 r)) (hQ : StrictAntiOn q (Icc (-r) r))
    (hsep : InjOn (p - q) (Icc (-r) r)) :
    ∀ᶠ d in 𝓝 0, {x ∈ Ioo (-r) r | p x = d ∨ q x = d}.ncard = if d < 0 then 3 else 1 := by
  have hn : -r < 0 := neg_neg_of_pos hr
  have z : (0 : ℝ) ∈ Icc (-r) r := ⟨hn.le, hr.le⟩
  have lr : -r ≤ r := hn.le.trans hr.le
  have lsub : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc le_rfl hr.le
  have rsub : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc hn.le le_rfl
  have pl : p (-r) < 0 := (hL (left_mem_Icc.mpr hn.le) (right_mem_Icc.mpr hn.le) hn).trans_eq p₀
  have pr : p r < 0 := (hR (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr).trans_eq p₀
  have ql : 0 < q (-r) := q₀.symm.trans_lt (hQ (left_mem_Icc.mpr lr) z hn)
  have qr : q r < 0 := (hQ z (right_mem_Icc.mpr lr) hr).trans_eq q₀
  have sep {x : ℝ} (hx : x ∈ Icc (-r) r) (he : p x = q x) : x = 0 :=
    hsep hx z (by simp [he, p₀, q₀])
  filter_upwards [Ioi_mem_nhds pl, Ioi_mem_nhds pr, Ioi_mem_nhds qr, Iio_mem_nhds ql]
    with d hpl hpr hqr hql
  obtain ⟨c, hc, hqc⟩ := intermediate_value_Ioo' lr hq ⟨hqr, hql⟩
  have uniqueQ {x : ℝ} (hx : x ∈ Ioo (-r) r) (he : q x = d) : x = c :=
    hQ.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hc) (he.trans hqc.symm)
  split_ifs with hd
  · obtain ⟨a, ha, hpa⟩ := intermediate_value_Ioo hn.le (hp.mono lsub)
      (show d ∈ Ioo (p (-r)) (p 0) by rw [p₀]; exact ⟨hpl, hd⟩)
    obtain ⟨b, hb, hpb⟩ := intermediate_value_Ioo' hr.le (hp.mono rsub)
      (show d ∈ Ioo (p r) (p 0) by rw [p₀]; exact ⟨hpr, hd⟩)
    have hac : a ≠ c := fun he => ha.2.ne (sep (lsub (Ioo_subset_Icc_self ha))
      (hpa.trans (he ▸ hqc.symm)))
    have hbc : b ≠ c := fun he => hb.1.ne' (sep (rsub (Ioo_subset_Icc_self hb))
      (hpb.trans (he ▸ hqc.symm)))
    refine ncard_eq_three.mpr ⟨a, b, c, (ha.2.trans hb.1).ne, hac, hbc, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, he | he⟩
      · rcases le_total x 0 with h | h
        · exact Or.inl (hL.injOn ⟨hx.1.le, h⟩ (Ioo_subset_Icc_self ha) (he.trans hpa.symm))
        · exact Or.inr (Or.inl (hR.injOn ⟨h, hx.2.le⟩ (Ioo_subset_Icc_self hb) (he.trans hpb.symm)))
      · exact Or.inr (Or.inr (uniqueQ hx he))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨ha.1, ha.2.trans hr⟩, Or.inl hpa⟩
      · exact ⟨⟨hn.trans hb.1, hb.2⟩, Or.inl hpb⟩
      · exact ⟨hc, Or.inr hqc⟩
  · refine ncard_eq_one.mpr ⟨c, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h => h ▸ ⟨hc, Or.inr hqc⟩⟩
    rintro ⟨hx, he | he⟩
    · rcases lt_trichotomy x 0 with h | rfl | h
      · exact (hd (he ▸ (hL ⟨hx.1.le, h.le⟩ (right_mem_Icc.mpr hn.le) h).trans_eq p₀)).elim
      · exact uniqueQ hx (q₀.trans (p₀.symm.trans he))
      · exact (hd (he ▸ (hR (left_mem_Icc.mpr hr.le) ⟨h.le, hx.2.le⟩ h).trans_eq p₀)).elim
    · exact uniqueQ hx he

/-- Suppose `p,q : ℝ → ℝ` both vanish at zero, `p` is `C²` there with `p′(0)=0` and `p″(0)<0`,
and `q` is `C¹` there with `q′(0)<0`. For any `s>0` there is `0<r<s` such that, for all
sufficiently small real `d`, the number of distinct `x` in `(-r,r)` with `p(x)=d` or `q(x)=d`
is three for `d<0` and one for `d≥0`.

Sources: Derived here by the mean value and intermediate value theorems; the configuration
occurs in Franci, Drion and Sepulchre, §3, Fig. 6B, https://doi.org/10.1137/120875016. -/
theorem local_fiber_count_of_fold_crossing {p q : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hp : ContDiffAt ℝ 2 p 0) (hq : ContDiffAt ℝ 1 q 0) (p₀ : p 0 = 0) (q₀ : q 0 = 0)
    (h₁ : deriv p 0 = 0) (h₂ : deriv (deriv p) 0 < 0) (hq₁ : deriv q 0 < 0) :
    ∃ r ∈ Ioo 0 s, ∀ᶠ d in 𝓝 0,
      {x ∈ Ioo (-r) r | p x = d ∨ q x = d}.ncard = if d < 0 then 3 else 1 := by
  have hpd : ContDiffAt ℝ 1 (deriv p) 0 := hp.derivWithin (by norm_num)
  have hdd : ContDiffAt ℝ 0 (deriv (deriv p)) 0 := hpd.derivWithin (by norm_num)
  have hqd : ContDiffAt ℝ 0 (deriv q) 0 := hq.derivWithin (by norm_num)
  have hsep : 0 < deriv p 0 - deriv q 0 := by linarith
  have ev : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ 2 p x ∧ ContDiffAt ℝ 1 q x ∧
      deriv (deriv p) x < 0 ∧ deriv q x < 0 ∧ 0 < deriv p x - deriv q x := by
    filter_upwards [hp.eventually (by norm_num), hq.eventually (by norm_num),
      hdd.continuousAt (Iio_mem_nhds h₂), hqd.continuousAt (Iio_mem_nhds hq₁),
      (hpd.continuousAt.sub hqd.continuousAt) (Ioi_mem_nhds hsep)] with x a b c e f
    exact ⟨a, b, c, e, f⟩
  obtain ⟨t, ht, he⟩ := Metric.mem_nhds_iff.mp ev
  let r := min t s / 2
  have hm := lt_min ht hs
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by dsimp [r]; linarith [min_le_right t s]
  have hrt : r < t := by dsimp [r]; linarith [min_le_left t s]
  have H {x : ℝ} (hx : x ∈ Icc (-r) r) := he (show x ∈ Metric.ball 0 t by
    rw [Real.ball_zero_eq_Ioo]; exact ⟨(neg_lt_neg hrt).trans_le hx.1, hx.2.trans_lt hrt⟩)
  have cp : ContinuousOn p (Icc (-r) r) := fun _ h => (H h).1.continuousAt.continuousWithinAt
  have cq : ContinuousOn q (Icc (-r) r) := fun _ h => (H h).2.1.continuousAt.continuousWithinAt
  have dp : StrictAntiOn (deriv p) (Icc (-r) r) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ h => ((H h).1.derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
    (fun _ h => (H (interior_subset h)).2.2.1)
  have dq : StrictAntiOn q (Icc (-r) r) := strictAntiOn_of_deriv_neg (convex_Icc _ _) cq
    (fun _ h => (H (interior_subset h)).2.2.2.1)
  have ds : StrictMonoOn (p - q) (Icc (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cp.sub cq)
    intro x hx
    have h := H (interior_subset hx)
    rw [deriv_sub (h.1.differentiableAt (by norm_num)) (h.2.1.differentiableAt (by norm_num))]
    exact h.2.2.2.2
  refine ⟨r, ⟨hr, hrs⟩, count_crossing_branches hr cp cq p₀ q₀ ?_ ?_ dq ds.injOn⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cp.mono (Icc_subset_Icc le_rfl hr.le))
    intro x hx
    rw [interior_Icc] at hx
    simpa only [h₁] using dp ⟨hx.1.le, (hx.2.trans hr).le⟩ ⟨by linarith, hr.le⟩ hx.2
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (cp.mono (Icc_subset_Icc (neg_nonpos.mpr hr.le) le_rfl))
    intro x hx
    rw [interior_Icc] at hx
    simpa only [h₁] using dp ⟨by linarith, hr.le⟩ ⟨by linarith [hx.1], hx.2.le⟩ hx.1

end Real
