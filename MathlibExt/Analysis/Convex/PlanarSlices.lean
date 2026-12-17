/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# Continuous slice endpoints of convex planar sets

A nonempty compact convex set in the plane is $\{(x,y) : a\le x\le b,\ l(x)\le y\le u(x)\}$ for
some $a\le b$. The endpoints $l(x)$ and $u(x)$ of each vertical slice satisfy $l(x)\le u(x)$
and depend continuously on $x$ throughout $[a,b]$, including at $a$ and $b$. A nonempty bounded open
convex set in the plane is $\{(x,y) : a<x<b,\ l(x)<y<u(x)\}$ for some $a<b$ and functions $l,u$
continuous on $[a,b]$, and likewise with the two coordinates exchanged.
-/

public section

open Set Metric Bornology Filter
open scoped Topology

namespace ConvexPlanarSlices

private abbrev Plane := ℝ × ℝ

private lemma chord_mem {K : Set Plane} (hK : Convex ℝ K) {x y q v t : ℝ}
    (h₁ : (x, y) ∈ K) (h₂ : (q, v) ∈ K) (ht : t ∈ uIcc x q) :
    (t, y + (t - x) / (q - x) * (v - y)) ∈ K := by
  by_cases h : q = x
  · subst q; have e : t = x := by simpa using ht
    simpa [e] using h₁
  let k := (t - x) / (q - x)
  have hk : k ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne h with hq | hq
    · rw [uIcc_of_ge hq.le] at ht
      exact ⟨(le_div_iff_of_neg (sub_neg.mpr hq)).mpr (by linarith [ht.2]),
        (div_le_one_of_neg (sub_neg.mpr hq)).mpr (by linarith [ht.1])⟩
    · rw [uIcc_of_le hq.le] at ht
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hq.le),
        (div_le_one (sub_pos.mpr hq)).mpr (by linarith [ht.2])⟩
  have H := hK h₁ h₂ (sub_nonneg.mpr hk.2) hk.1 (show 1 - k + k = 1 by ring)
  convert H using 1
  apply Prod.ext
  · change t = (1 - k) * x + k * q; dsimp [k]; field_simp [sub_ne_zero.mpr h]; ring
  · change y + k * (v - y) = (1 - k) * y + k * v; ring

/-- **A continuous section through any prescribed point of a convex planar set.**
Suppose a convex subset $K$ of the plane contains $(a,u),(x,y),(b,v)$ with $a\le x\le b$.
There is a continuous real function $s$ with $s(x)=y$ and $(t,s(t))\in K$ for every
$t\in[a,b]$. Both $x=a$ and $x=b$ are allowed.

Source: proved here. This lemma is derived here as a step toward the statement posed as an
exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6,
Exercise 10.6.2, p. 133: a convex bounded domain with piecewise smooth boundary is a type III
domain (as defined on p. 129). -/
theorem exists_continuous_section {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {a b x u v y : ℝ}
    (ha : (a, u) ∈ K) (hb : (b, v) ∈ K) (hp : (x, y) ∈ K) (hx : x ∈ Icc a b) :
    ∃ s : ℝ → ℝ, Continuous s ∧ s x = y ∧ ∀ t ∈ Icc a b, (t, s t) ∈ K := by
  let f := fun t => y + (t - x) / (a - x) * (u - y)
  let g := fun t => y + (t - x) / (b - x) * (v - y)
  refine ⟨fun t => if t ≤ x then f t else g t, ?_, by simp [f], ?_⟩
  · exact (show Continuous f by unfold f; fun_prop).if_le
      (show Continuous g by unfold g; fun_prop) continuous_id continuous_const
      (fun t ht => by change t = x at ht; simp [f, g, ht])
  · intro t ht
    change (t, if t ≤ x then f t else g t) ∈ K
    split_ifs with htx
    · exact chord_mem hK hp ha ((uIcc_of_ge hx.1) ▸ ⟨ht.1, htx⟩)
    · exact chord_mem hK hp hb ((uIcc_of_le hx.2) ▸ ⟨(not_le.mp htx).le, ht.2⟩)

private lemma continuous_lower {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hmem : ∀ x ∈ Icc a b, (x, f x) ∈ K)
    (hmin : ∀ x ∈ Icc a b, ∀ y, (x, y) ∈ K → f x ≤ y) : ContinuousOn f (Icc a b) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro r hr
    let P := Prod.fst '' (K ∩ Prod.snd ⁻¹' Iic r)
    have hP : IsClosed P := ((hK.inter_right (isClosed_Iic.preimage continuous_snd)).image
      continuous_fst).isClosed
    have hxp : x ∉ P := by
      rintro ⟨⟨z, y⟩, ⟨hy, hyr⟩, rfl⟩
      exact hr.not_ge ((hmin z hx y hy).trans hyr)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hP.isOpen_compl.mem_nhds hxp)] with t ht htp
    exact lt_of_not_ge (fun h => htp ⟨(t, f t), ⟨hmem t ht, h⟩, rfl⟩)
  · intro r hr
    obtain ⟨s, hs, hval, hgraph⟩ := exists_continuous_section hc
      (hmem a (left_mem_Icc.mpr hab)) (hmem b (right_mem_Icc.mpr hab)) (hmem x hx) hx
    have hslt : ∀ᶠ t in 𝓝 x, s t < r := hs.continuousAt.eventually_lt continuousAt_const (hval ▸ hr)
    filter_upwards [self_mem_nhdsWithin, hslt.filter_mono nhdsWithin_le_nhds] with t ht htr
    exact (hmin t ht _ (hgraph t ht)).trans_lt htr

/-- **Continuous endpoints of the vertical slices of a compact convex planar set.**
A nonempty compact convex set $K\subseteq\mathbb R^2$ projects onto a closed interval $[a,b]$.
There are continuous functions $l,u$ on $[a,b]$ with $l(x)\le u(x)$ there, and
$(x,y)\in K$ exactly when $a\le x\le b$ and $l(x)\le y\le u(x)$. The endpoints of the
projected interval are included; vertical boundary segments and singleton projections are allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.2, p. 133, asks for the two graph descriptions of p. 129 for a bounded convex domain
with piecewise smooth boundary. The closed-set result here, including degenerate slices,
is derived here. -/
theorem exists_closed_vertical_strip {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) : ∃ (a b : ℝ) (l u : ℝ → ℝ), a ≤ b ∧ ContinuousOn l (Icc a b) ∧
    ContinuousOn u (Icc a b) ∧ (∀ x ∈ Icc a b, l x ≤ u x) ∧
    ∀ x y, (x, y) ∈ K ↔ x ∈ Icc a b ∧ y ∈ Icc (l x) (u x) := by
  let P := Prod.fst '' K
  have hp : IsCompact P := hk.image continuous_fst
  have hp' : IsConnected P := (hc.isConnected hne).image _ continuous_fst.continuousOn
  let a := sInf P
  let b := sSup P
  have heq : P = Icc a b := eq_Icc_of_connected_compact hp' hp
  have hab : a ≤ b := nonempty_Icc.mp (heq ▸ hp'.nonempty)
  let F := fun x : ℝ => Prod.snd '' (K ∩ Prod.fst ⁻¹' ({x} : Set ℝ))
  have hF (x y) : y ∈ F x ↔ (x, y) ∈ K := by
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hzt, hz⟩, rfl⟩; obtain rfl : z = x := hz; exact hzt
    · exact fun h => ⟨(x, y), ⟨h, rfl⟩, rfl⟩
  have hK (x) : IsCompact (F x) :=
    (hk.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  have hN (x) (hx : x ∈ Icc a b) : (F x).Nonempty := by
    obtain ⟨⟨t, y⟩, hy, rfl⟩ := (heq.symm ▸ hx : x ∈ P)
    exact ⟨y, (hF t y).mpr hy⟩
  let l := fun x => sInf (F x)
  let u := fun x => sSup (F x)
  have hlo (x) (hx : x ∈ Icc a b) := (hF x _).mp ((hK x).sInf_mem (hN x hx))
  have hup (x) (hx : x ∈ Icc a b) := (hF x _).mp ((hK x).sSup_mem (hN x hx))
  have hmin (x) (_ : x ∈ Icc a b) (y) (hy : (x, y) ∈ K) : l x ≤ y :=
    csInf_le (hK x).bddBelow ((hF x y).mpr hy)
  have hmax (x) (_ : x ∈ Icc a b) (y) (hy : (x, y) ∈ K) : y ≤ u x :=
    le_csSup (hK x).bddAbove ((hF x y).mpr hy)
  have huCont : ContinuousOn u (Icc a b) := by
    intro x hx
    apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨s, hs, hv, hgraph⟩ := exists_continuous_section hc
        (hup a (left_mem_Icc.mpr hab)) (hup b (right_mem_Icc.mpr hab)) (hup x hx) hx
      have H : ∀ᶠ t in 𝓝 x, r < s t := continuousAt_const.eventually_lt hs.continuousAt (hv ▸ hr)
      filter_upwards [self_mem_nhdsWithin, H.filter_mono nhdsWithin_le_nhds] with t ht htr
      exact htr.trans_le (hmax t ht _ (hgraph t ht))
    · intro r hr
      let Q := Prod.fst '' (K ∩ Prod.snd ⁻¹' Ici r)
      have hQ : IsClosed Q := ((hk.inter_right (isClosed_Ici.preimage continuous_snd)).image
        continuous_fst).isClosed
      have hxq : x ∉ Q := by
        rintro ⟨⟨z, y⟩, ⟨hy, hry⟩, rfl⟩; exact hr.not_ge (le_trans hry (hmax z hx y hy))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hQ.isOpen_compl.mem_nhds hxq)] with t ht htq
      exact lt_of_not_ge (fun h => htq ⟨(t, u t), ⟨hup t ht, h⟩, rfl⟩)
  refine ⟨a, b, l, u, hab, continuous_lower hk hc hab hlo hmin, huCont,
    fun x hx => hmin x hx _ (hup x hx), ?_⟩
  intro x y
  constructor
  · intro h; have hx : x ∈ Icc a b := heq ▸ mem_image_of_mem Prod.fst h
    exact ⟨hx, hmin x hx y h, hmax x hx y h⟩
  · rintro ⟨hx, hy⟩
    have hv : Convex ℝ {t : ℝ | (x, t) ∈ K} := by
      intro s hs t ht α β hα hβ hab'
      have H := hc hs ht hα hβ hab'
      change (α * x + β * x, α * s + β * t) ∈ K at H
      rwa [← add_mul, hab', one_mul] at H
    exact hv.ordConnected.out (hlo x hx) (hup x hx) hy

private lemma interior_strip {K : Set Plane} {a b : ℝ} {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hK : ∀ x y, (x, y) ∈ K ↔ x ∈ Icc a b ∧ y ∈ Icc (l x) (u x)) (x y : ℝ) :
    (x, y) ∈ interior K ↔ x ∈ Ioo a b ∧ y ∈ Ioo (l x) (u x) := by
  constructor
  · intro h
    have hn := mem_interior_iff_mem_nhds.mp h
    have hxN : (fun t : ℝ => (t, y)) ⁻¹' K ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hn
    have hyN : (fun t : ℝ => (x, t)) ⁻¹' K ∈ 𝓝 y :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hn
    rw [← interior_Icc, ← interior_Icc (a := l x), mem_interior_iff_mem_nhds,
      mem_interior_iff_mem_nhds]
    exact ⟨mem_of_superset hxN (fun t ht => ((hK t y).mp ht).1),
      mem_of_superset hyN (fun t ht => ((hK x t).mp ht).2)⟩
  · rintro ⟨hx, hy⟩
    have hnx := Icc_mem_nhds hx.1 hx.2
    have hc₁ : ContinuousAt (fun p : Plane => l p.1) (x, y) :=
      ((hl x (Ioo_subset_Icc_self hx)).continuousAt hnx).comp continuous_fst.continuousAt
    have hc₂ : ContinuousAt (fun p : Plane => u p.1) (x, y) :=
      ((hu x (Ioo_subset_Icc_self hx)).continuousAt hnx).comp continuous_fst.continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hnx,
      hc₁.eventually_lt continuous_snd.continuousAt hy.1,
      continuous_snd.continuousAt.eventually_lt hc₂ hy.2] with z hz hlz huz
    exact (hK z.1 z.2).mpr ⟨hz, hlz.le, huz.le⟩

private lemma open_vertical {U : Set Plane} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : Convex ℝ U) (hn : U.Nonempty) :
    ∃ (a b : ℝ) (l u : ℝ → ℝ), a < b ∧ ContinuousOn l (Icc a b) ∧ ContinuousOn u (Icc a b) ∧
      ∀ x y, (x, y) ∈ U ↔ x ∈ Ioo a b ∧ y ∈ Ioo (l x) (u x) := by
  obtain ⟨a, b, l, u, -, hl, hu, -, hK⟩ :=
    exists_closed_vertical_strip hb.isCompact_closure hc.closure (hn.mono subset_closure)
  have hInt : interior (closure U) = U :=
    (hc.interior_closure_eq_interior_of_nonempty_interior (ho.interior_eq.symm ▸ hn)).trans
      ho.interior_eq
  have h (x y : ℝ) := interior_strip hl hu hK x y
  simp only [hInt] at h
  obtain ⟨⟨x, y⟩, hp⟩ := hn
  have hx := ((h x y).mp hp).1
  exact ⟨a, b, l, u, hx.1.trans hx.2, hl, hu, h⟩

/-- **A bounded open convex planar domain has continuous slice endpoints in both coordinates.**
Let $U$ be a nonempty bounded open convex subset of the plane. There are $a<b$ and continuous
functions $l,u$ on $[a,b]$ such that $(x,y)\in U$ exactly when $a<x<b$ and $l(x)<y<u(x)$.
There are also $c<d$ and continuous functions $h,k$ on $[c,d]$ such that membership is
equivalent to $c<y<d$ and $h(y)<x<k(y)$. In both cases continuity is up to the two endpoints.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.6, Exercise 10.6.2, p. 133, with the definition of the two graph descriptions on p. 129. The
book assumes a piecewise smooth boundary; the two descriptions without that extra hypothesis are
derived here. -/
theorem exists_vertical_and_horizontal_strips {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : Convex ℝ U) (hn : U.Nonempty) :
    (∃ (a b : ℝ) (l u : ℝ → ℝ), a < b ∧ ContinuousOn l (Icc a b) ∧ ContinuousOn u (Icc a b) ∧
      ∀ x y, (x, y) ∈ U ↔ x ∈ Ioo a b ∧ y ∈ Ioo (l x) (u x)) ∧
    (∃ (c d : ℝ) (h k : ℝ → ℝ), c < d ∧ ContinuousOn h (Icc c d) ∧ ContinuousOn k (Icc c d) ∧
      ∀ x y, (x, y) ∈ U ↔ y ∈ Ioo c d ∧ x ∈ Ioo (h y) (k y)) := by
  refine ⟨open_vertical ho hb hc hn, ?_⟩
  let V := Prod.swap ⁻¹' U
  have ho' : IsOpen V := ho.preimage continuous_swap
  have hb' : Bornology.IsBounded V := (hb.isCompact_closure.image continuous_swap).isBounded.subset
    (fun p hp => ⟨p.swap, subset_closure hp, rfl⟩)
  have hc' : Convex ℝ V := hc.linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  obtain ⟨p, hp⟩ := hn
  obtain ⟨c, d, h, k, hcd, hh, hk, hV⟩ := open_vertical ho' hb' hc' ⟨p.swap, hp⟩
  exact ⟨c, d, h, k, hcd, hh, hk, fun x y => hV y x⟩

end ConvexPlanarSlices
