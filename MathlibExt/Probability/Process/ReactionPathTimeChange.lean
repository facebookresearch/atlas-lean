/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retiming one jump in a Skorokhod path -/

@[expose] public section

open Set
open scoped NNReal

namespace ReactionPathTimeChange

-- Linear interpolation through (0,0), (u,v), (T,T), extended linearly on the two rays.
@[nolint docBlame] noncomputable def retime (T u v x : ℝ) : ℝ :=
  if x ≤ u then x / u * v else v + (x - u) / (T - u) * (T - v)

lemma retime_continuous {T u v : ℝ} (hu0 : 0 < u) :
    Continuous (retime T u v) := by
  unfold retime
  apply Continuous.if
  · intro x hx
    change x ∈ frontier (Iic u) at hx
    rw [frontier_Iic] at hx
    have hx' : x = u := hx
    subst x
    simp [hu0.ne']
  · exact (continuous_id.div_const u).mul continuous_const
  · exact continuous_const.add
      (((continuous_id.sub continuous_const).div_const (T - u)).mul continuous_const)

lemma retime_strictMono {T u v : ℝ} (hu0 : 0 < u) (huT : u < T)
    (hv0 : 0 < v) (hvT : v < T) : StrictMono (retime T u v) := by
  intro x y hxy
  unfold retime
  by_cases hx : x ≤ u
  · rw [ite_eq_left hx]
    by_cases hy : y ≤ u
    · rw [ite_eq_left hy]
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hxy hu0) hv0
    · rw [ite_eq_right hy]
      have hleft : x / u * v ≤ v := by
        have h := (div_le_one hu0).2 hx
        simpa using mul_le_mul_of_nonneg_right h hv0.le
      have hright : 0 < (y - u) / (T - u) * (T - v) :=
        mul_pos (div_pos (sub_pos.mpr (lt_of_not_ge hy)) (sub_pos.mpr huT)) (sub_pos.mpr hvT)
      linarith
  · have hy : ¬ y ≤ u := fun hy ↦ hx (hxy.le.trans hy)
    rw [ite_eq_right hx, ite_eq_right hy]
    have hlt := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (sub_lt_sub_right hxy u)
      (sub_pos.mpr huT)) (sub_pos.mpr hvT)
    linarith only [hlt]

lemma retime_zero {T u v : ℝ} (hu : 0 < u) : retime T u v 0 = 0 := by
  simp [retime, hu.le]

lemma retime_knot {T u v : ℝ} (hu : 0 < u) : retime T u v u = v := by
  simp [retime, hu.ne']

lemma retime_end {T u v : ℝ} (huT : u < T) : retime T u v T = T := by
  simp [retime, not_le.mpr huT, sub_ne_zero.mpr huT.ne']

-- Each displacement is between zero and the displacement of the interior knot.
lemma retime_displacement_le {T u v x : ℝ} (hu0 : 0 < u) (huT : u < T)
    (h0 : 0 ≤ x) (hT : x ≤ T) : |retime T u v x - x| ≤ |v - u| := by
  by_cases hx : x ≤ u
  · rw [retime, ite_eq_left hx]
    have he : x / u * v - x = x / u * (v - u) := by field_simp
    rw [he, abs_mul, abs_of_nonneg (div_nonneg h0 hu0.le)]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one hu0).2 hx) (abs_nonneg (v - u))
  · rw [retime, ite_eq_right hx]
    have hTu : 0 < T - u := sub_pos.mpr huT
    have he : v + (x - u) / (T - u) * (T - v) - x = (T - x) / (T - u) * (v - u) := by
      field_simp
      ring
    rw [he, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hT) hTu.le)]
    have hh : (T - x) / (T - u) ≤ 1 := (div_le_one hTu).2 (by linarith)
    simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (v - u))

lemma exists_retime_constituent {T u v : ℝ} (hu0 : 0 < u) (huT : u < T)
    (hv0 : 0 < v) (hvT : v < T) :
    ∃ γ : Icc (0 : ℝ) T ≃o Icc 0 T,
      γ ⟨u, hu0.le, huT.le⟩ = ⟨v, hv0.le, hvT.le⟩ ∧
      ∀ x : Icc (0 : ℝ) T, |(γ x : ℝ) - x| ≤ |v - u| := by
  let g := retime T u v
  have hg : StrictMono g := retime_strictMono hu0 huT hv0 hvT
  have hg0 : g 0 = 0 := retime_zero hu0
  have hgT : g T = T := retime_end huT
  let q (x : Icc (0 : ℝ) T) : Icc (0 : ℝ) T :=
    ⟨g x, by simpa only [hg0] using hg.monotone x.2.1,
      by simpa only [hgT] using hg.monotone x.2.2⟩
  have hq : StrictMono q := fun x y h ↦ hg h
  have hs : Function.Surjective q := by
    intro y
    have hi := intermediate_value_Icc (hu0.trans huT).le
      (retime_continuous (T := T) (v := v) hu0).continuousOn
    change Icc (g 0) (g T) ⊆ g '' Icc 0 T at hi
    rw [hg0, hgT] at hi
    obtain ⟨x, hx, he⟩ := hi y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  refine ⟨hq.orderIsoOfSurjective q hs, Subtype.ext (retime_knot hu0), ?_⟩
  exact fun x ↦ retime_displacement_le hu0 huT x.2.1 x.2.2

-- Transfer the real construction to the time type of the path model.
@[nolint docBlame] noncomputable def toRealInterval (T : ℝ≥0) :
    Icc (0 : ℝ≥0) T ≃o Icc (0 : ℝ) (T : ℝ) := by
  let f (t : Icc (0 : ℝ≥0) T) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨(t.1 : ℝ), NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr t.2.2⟩
  refine StrictMono.orderIsoOfSurjective f (fun _ _ h ↦ NNReal.coe_lt_coe.mpr h) ?_
  intro y
  have h : (y.1.toNNReal : ℝ) = y.1 := Real.coe_toNNReal _ y.2.1
  refine ⟨⟨y.1.toNNReal, zero_le, NNReal.coe_le_coe.mp ?_⟩, Subtype.ext h⟩
  exact h.symm ▸ y.2.2

/-- **A time change aligning one interior jump.** For $0<u,v<T$ in the nonnegative real
interval $[0,T]$, there is an increasing bijection of the interval that sends $u$ to $v$. Its
maximum displacement from the identity is at most $|v-u|$, measured in the reals.

Source: derived here by piecewise linear interpolation through $(0,0)$, $(u,v)$ and $(T,T)$. -/
theorem exists_retime_Icc_nnreal {T u v : ℝ≥0} (hu0 : 0 < u) (huT : u < T)
    (hv0 : 0 < v) (hvT : v < T) :
    ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
      γ ⟨u, hu0.le, huT.le⟩ = ⟨v, hv0.le, hvT.le⟩ ∧
      ∀ x : Icc (0 : ℝ≥0) T, |((γ x : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ)| ≤ |(v : ℝ) - u| := by
  let e := toRealInterval T
  obtain ⟨γ, hk, hd⟩ := exists_retime_constituent
    (NNReal.coe_lt_coe.mpr hu0) (NNReal.coe_lt_coe.mpr huT)
    (NNReal.coe_lt_coe.mpr hv0) (NNReal.coe_lt_coe.mpr hvT)
  let δ := (e.trans γ).trans e.symm
  have heq (x : Icc (0 : ℝ≥0) T) : e x =
      ⟨(x.1 : ℝ), NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr x.2.2⟩ := rfl
  refine ⟨δ, e.injective ?_, fun x ↦ ?_⟩
  · change e (e.symm (γ (e ⟨u, hu0.le, huT.le⟩))) = e ⟨v, hv0.le, hvT.le⟩
    rw [e.apply_symm_apply, heq, heq]
    exact hk
  · have hx : e (δ x) = γ (e x) := by simp only [δ, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    have he := congrArg Subtype.val hx
    change ((δ x : ℝ≥0) : ℝ) = (γ (e x) : ℝ) at he
    rw [he]
    exact hd (e x)

/-- **Extending an interval time change.** An increasing bijection of a closed interval of a
linear order extends to an increasing bijection of the whole order, fixing points outside the
interval.

Source: derived here by using the given bijection inside and the identity outside. -/
theorem exists_orderIso_extend_Icc {α : Type*} [LinearOrder α] {a b : α}
    (e : Icc a b ≃o Icc a b) :
    ∃ g : α ≃o α,
      (∀ x (hx : x ∈ Icc a b), g x = (e ⟨x, hx⟩ : α)) ∧
      (∀ x, x ∉ Icc a b → g x = x) := by
  classical
  let f (x : α) := if hx : x ∈ Icc a b then (e ⟨x, hx⟩ : α) else x
  have hon (x : α) (hx : x ∈ Icc a b) : f x = (e ⟨x, hx⟩ : α) := by
    unfold f
    exact dite_eq_left hx
  have hoff (x : α) (hx : x ∉ Icc a b) : f x = x := by
    unfold f
    exact dite_eq_right hx
  have hmono : StrictMono f := by
    intro x y hx_y
    by_cases hx : x ∈ Icc a b
    · rw [hon x hx]
      by_cases hy : y ∈ Icc a b
      · rw [hon y hy]
        exact e.strictMono (show (⟨x, hx⟩ : Icc a b) < ⟨y, hy⟩ from hx_y)
      · rw [hoff y hy]
        have hyb : b < y := lt_of_not_ge fun h ↦ hy ⟨hx.1.trans hx_y.le, h⟩
        exact ((e ⟨x, hx⟩).2.2).trans_lt hyb
    · rw [hoff x hx]
      by_cases hy : y ∈ Icc a b
      · rw [hon y hy]
        have hxa : x < a := lt_of_not_ge fun h ↦ hx ⟨h, hx_y.le.trans hy.2⟩
        exact hxa.trans_le (e ⟨y, hy⟩).2.1
      · rwa [hoff y hy]
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ Icc a b
    · let x := e.symm ⟨y, hy⟩
      refine ⟨x.val, (hon x.val x.2).trans ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    · exact ⟨y, hoff y hy⟩
  exact ⟨hmono.orderIsoOfSurjective f hsurj, hon, hoff⟩

/-- **Combining disjoint time changes.** Given pairwise disjoint subsets of a linear order and
an increasing bijection for each subset that fixes its complement, the bijections can be joined
into one increasing bijection, agreeing with each on its subset and fixing every remaining point.

Source: derived here using preservation of each subset and its complement. -/
theorem exists_orderIso_patch_disjoint {α ι : Type*} [LinearOrder α]
    (S : ι → Set α) (e : ι → α ≃o α)
    (hdis : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hfix : ∀ i x, x ∉ S i → e i x = x) :
    ∃ g : α ≃o α, (∀ i x, x ∈ S i → g x = e i x) ∧
      (∀ x, (∀ i, x ∉ S i) → g x = x) := by
  classical
  let f (x : α) := if hx : ∃ i, x ∈ S i then e (Classical.choose hx) x else x
  have hi_mem {i : ι} {x : α} (hx : x ∈ S i) : e i x ∈ S i := by
    by_contra h
    have he : e i (e i x) = e i x := hfix i _ h
    exact h (((e i).injective he).symm ▸ hx)
  have hon (i : ι) (x : α) (hxi : x ∈ S i) : f x = e i x := by
    let h : ∃ j, x ∈ S j := ⟨i, hxi⟩
    have he : Classical.choose h = i := by
      by_contra hne
      exact (disjoint_left.mp (hdis hne) (Classical.choose_spec h)) hxi
    simp [f, h, he]
  have hoff (x : α) (h : ∀ i, x ∉ S i) : f x = x := by simp [f, h]
  have hmono : StrictMono f := by
    intro x y hxy
    by_cases hx : ∃ i, x ∈ S i
    · obtain ⟨i, hxi⟩ := hx
      rw [hon i x hxi]
      by_cases hy : ∃ j, y ∈ S j
      · obtain ⟨j, hyj⟩ := hy
        rw [hon j y hyj]
        by_cases hij : i = j
        · subst j
          exact (e i).strictMono hxy
        · have hnyi : y ∉ S i := disjoint_left.mp (hdis (Ne.symm hij)) hyj
          have hxj : e i x ∉ S j := disjoint_left.mp (hdis hij) (hi_mem hxi)
          have h₁ : e i x < y := by simpa only [hfix i y hnyi] using (e i).strictMono hxy
          simpa only [hfix j (e i x) hxj] using (e j).strictMono h₁
      · have hn : ∀ i, y ∉ S i := fun i h ↦ hy ⟨i, h⟩
        rw [hoff y hn]
        simpa only [hfix i y (hn i)] using (e i).strictMono hxy
    · have hn : ∀ i, x ∉ S i := fun i h ↦ hx ⟨i, h⟩
      rw [hoff x hn]
      by_cases hy : ∃ j, y ∈ S j
      · obtain ⟨j, hyj⟩ := hy
        rw [hon j y hyj]
        simpa only [hfix j x (hn j)] using (e j).strictMono hxy
      · rw [hoff y (fun i h ↦ hy ⟨i, h⟩)]
        exact hxy
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : ∃ i, y ∈ S i
    · obtain ⟨i, hyi⟩ := hy
      let x := (e i).symm y
      have hx : x ∈ S i := by
        by_contra hn
        have h : e i x = y := (e i).apply_symm_apply y
        have hxy : x = y := (hfix i x hn).symm.trans h
        exact hn (hxy.symm ▸ hyi)
      exact ⟨x, (hon i x hx).trans ((e i).apply_symm_apply y)⟩
    · exact ⟨y, hoff y (fun i h ↦ hy ⟨i, h⟩)⟩
  exact ⟨hmono.orderIsoOfSurjective f hsurj, hon, hoff⟩

-- Send a translated interval of nonnegative reals to a real interval starting at zero.
@[nolint docBlame] noncomputable def translatedInterval (a b : ℝ≥0) :
    Icc a b ≃o Icc (0 : ℝ) ((b : ℝ) - a) := by
  let f (x : Icc a b) : Icc (0 : ℝ) ((b : ℝ) - a) :=
    ⟨(x.1 : ℝ) - a, sub_nonneg.mpr (NNReal.coe_le_coe.mpr x.2.1),
      sub_le_sub_right (NNReal.coe_le_coe.mpr x.2.2) _⟩
  refine StrictMono.orderIsoOfSurjective f
    (fun _ _ h ↦ sub_lt_sub_right (NNReal.coe_lt_coe.mpr h) _) ?_
  intro y
  have h0 : 0 ≤ (y : ℝ) + a := add_nonneg y.2.1 (NNReal.coe_nonneg a)
  have hy : (((y : ℝ) + a).toNNReal : ℝ) = (y : ℝ) + a := Real.coe_toNNReal _ h0
  refine ⟨⟨((y : ℝ) + a).toNNReal, NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_⟩,
    Subtype.ext ?_⟩
  · rw [hy]
    linarith [y.2.1]
  · rw [hy]
    linarith [y.2.2]
  · change (((y : ℝ) + a).toNNReal : ℝ) - a = y.1
    rw [hy, add_sub_cancel_right]

/-- **A time change supported on one open interval.** For two interior times $u,v$ of an
interval $(a,b)$ in the nonnegative reals, there is an increasing bijection of the entire
half-line sending $u$ to $v$ and fixing the complement of $(a,b)$. Its displacement is at most
$|v-u|$, measured in the reals.

Source: derived here by shifting the interval, lining up one knot, and extending by identity. -/
theorem exists_retime_support_Ioo {a b u v : ℝ≥0} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    ∃ g : ℝ≥0 ≃o ℝ≥0, g u = v ∧ (∀ x, x ∉ Ioo a b → g x = x) ∧
      (∀ x, |((g x : ℝ≥0) : ℝ) - (x : ℝ)| ≤ |(v : ℝ) - u|) := by
  let e := translatedInterval a b
  have h₁ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu.1)
  have h₂ := sub_lt_sub_right (NNReal.coe_lt_coe.mpr hu.2) (a : ℝ)
  have h₃ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hv.1)
  have h₄ := sub_lt_sub_right (NNReal.coe_lt_coe.mpr hv.2) (a : ℝ)
  obtain ⟨γ, hk, hbγ⟩ := exists_retime_constituent h₁ h₂ h₃ h₄
  let δ := (e.trans γ).trans e.symm
  have e_apply (t : Icc a b) : e t =
      ⟨(t.1 : ℝ) - a, sub_nonneg.mpr (NNReal.coe_le_coe.mpr t.2.1),
        sub_le_sub_right (NNReal.coe_le_coe.mpr t.2.2) _⟩ := rfl
  have hδ (t : Icc a b) : e (δ t) = γ (e t) := by
    change e (e.symm (γ (e t))) = γ (e t)
    exact e.apply_symm_apply _
  obtain ⟨g, hg, hfix⟩ := exists_orderIso_extend_Icc δ
  have hab : a ≤ b := hu.1.le.trans hu.2.le
  have ha : g a = a := by
    let p : Icc a b := ⟨a, le_rfl, hab⟩
    have hp : p ≤ δ.symm p := (δ.symm p).2.1
    have h := δ.monotone hp
    rw [δ.apply_symm_apply] at h
    exact (hg a p.2).trans (le_antisymm h (δ p).2.1)
  have hb : g b = b := by
    let p : Icc a b := ⟨b, hab, le_rfl⟩
    have hp : δ.symm p ≤ p := (δ.symm p).2.2
    have h := δ.monotone hp
    rw [δ.apply_symm_apply] at h
    exact (hg b p.2).trans (le_antisymm (δ p).2.2 h)
  have hku : δ ⟨u, hu.1.le, hu.2.le⟩ = ⟨v, hv.1.le, hv.2.le⟩ := by
    apply e.injective
    rw [hδ, e_apply, e_apply]
    exact hk
  refine ⟨g, (hg u ⟨hu.1.le, hu.2.le⟩).trans (congrArg Subtype.val hku), ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ Icc a b
    · rcases h.1.lt_or_eq with hax | hax
      · rcases h.2.lt_or_eq with hxb | hxb
        · exact (hx ⟨hax, hxb⟩).elim
        · exact hxb ▸ hb
      · exact hax.symm ▸ ha
    · exact hfix x h
  · intro x
    by_cases hx : x ∈ Icc a b
    · let p := (⟨x, hx⟩ : Icc a b)
      have h := hbγ (e p)
      rw [← hδ, e_apply, e_apply] at h
      simp only at h
      have hr : ((δ p).1 : ℝ) - a - ((x : ℝ) - a) = ((δ p).1 : ℝ) - x := by ring
      have hs : (v : ℝ) - a - ((u : ℝ) - a) = (v : ℝ) - u := by ring
      rw [hr, hs] at h
      rw [hg _ hx]
      exact h
    · simpa only [hfix _ hx, sub_self, abs_zero] using abs_nonneg ((v : ℝ) - u)

-- Aligning finitely separated knots. In each of a disjoint family of open intervals, align one
-- pair of interior knots. The increasing bijection fixes both horizon endpoints and has at most
-- the greatest allowed knot displacement.
--
-- Source: derived here by joining the one-knot time changes on their disjoint supports.
theorem exists_align_knots {ι : Type*} {T : ℝ≥0} {D : ℝ}
    (hD : 0 ≤ D) (a b u v : ι → ℝ≥0)
    (hu : ∀ i, u i ∈ Ioo (a i) (b i)) (hv : ∀ i, v i ∈ Ioo (a i) (b i))
    (hT : ∀ i, b i ≤ T) (hdis : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hd : ∀ i, |(v i : ℝ) - (u i : ℝ)| ≤ D) :
    ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
      (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| ≤ D) ∧
      ∀ i, (γ ⟨u i, zero_le, (hu i).2.le.trans (hT i)⟩ : ℝ≥0) = v i := by
  choose e he_jump he_fix he_dist using fun i ↦ exists_retime_support_Ioo (hu i) (hv i)
  obtain ⟨g, hg, hfix⟩ := exists_orderIso_patch_disjoint (fun i ↦ Ioo (a i) (b i)) e hdis he_fix
  have hg0 : g 0 = 0 := hfix 0 (fun i hi ↦ (not_lt_of_ge zero_le) hi.1)
  have hgT : g T = T := hfix T (fun i hi ↦ hi.2.not_ge (hT i))
  let f (t : Icc (0 : ℝ≥0) T) : Icc (0 : ℝ≥0) T :=
    ⟨g t, by simpa only [hg0] using g.monotone t.2.1,
      by simpa only [hgT] using g.monotone t.2.2⟩
  have hs : StrictMono f := fun _ _ h ↦ g.strictMono h
  have hsurj : Function.Surjective f := by
    intro t
    have h₀ : g.symm 0 = 0 := g.injective (by rw [g.apply_symm_apply, hg0])
    have h₁ : g.symm T = T := g.injective (by rw [g.apply_symm_apply, hgT])
    refine ⟨⟨g.symm t, by simpa only [h₀] using g.symm.monotone t.2.1,
      by simpa only [h₁] using g.symm.monotone t.2.2⟩, Subtype.ext (g.apply_symm_apply _)⟩
  refine ⟨hs.orderIsoOfSurjective f hsurj, ?_, fun i ↦ ?_⟩
  · intro t
    change |(g t : ℝ) - (t.1 : ℝ)| ≤ D
    by_cases ht : ∃ i, (t : ℝ≥0) ∈ Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := ht
      rw [hg i t hi]
      exact (he_dist i t).trans (hd i)
    · rw [hfix t (fun i hi ↦ ht ⟨i, hi⟩), sub_self, abs_zero]
      exact hD
  · exact (hg i _ (hu i)).trans (he_jump i)

-- Retiming paths with one corresponding jump in each cell. Let disjoint open cells lie within
-- $[0,T]$. Two paths have the same values before and after their respective jumps in each cell,
-- and agree elsewhere. If corresponding jump times differ by at most $D\geq 0$, an increasing
-- bijection of $[0,T]$ identifies the paths exactly and displaces time by at most $D$.
--
-- Source: derived here by interpolating in each cell with a jump and fixing the remaining times.
theorem exists_retime_of_matching_single_jumps {ι E : Type*} {T : ℝ≥0} {D : ℝ}
    (hD : 0 ≤ D) (a b u v : ι → ℝ≥0) (L R : ι → E) (X Y : ℝ≥0 → E)
    (hu : ∀ i, u i ∈ Ioo (a i) (b i)) (hv : ∀ i, v i ∈ Ioo (a i) (b i))
    (hT : ∀ i, b i ≤ T) (hdis : Pairwise fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hd : ∀ i, |(v i : ℝ) - (u i : ℝ)| ≤ D)
    (hX : ∀ i t, t ∈ Ioo (a i) (b i) → X t = if t < u i then L i else R i)
    (hY : ∀ i t, t ∈ Ioo (a i) (b i) → Y t = if t < v i then L i else R i)
    (hoff : ∀ t ∈ Icc 0 T, (∀ i, t ∉ Ioo (a i) (b i)) → X t = Y t) :
    ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
      (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| ≤ D) ∧
      (∀ t, Y (γ t) = X t) := by
  choose e he_jump he_fix he_dist using fun i ↦ exists_retime_support_Ioo (hu i) (hv i)
  obtain ⟨g, hg, hfix⟩ := exists_orderIso_patch_disjoint (fun i ↦ Ioo (a i) (b i)) e hdis he_fix
  have hg0 : g 0 = 0 := hfix 0 (fun i hi ↦ (not_lt_of_ge zero_le) hi.1)
  have hgT : g T = T := hfix T (fun i hi ↦ hi.2.not_ge (hT i))
  let f (t : Icc (0 : ℝ≥0) T) : Icc (0 : ℝ≥0) T :=
    ⟨g t, by simpa only [hg0] using g.monotone t.2.1,
      by simpa only [hgT] using g.monotone t.2.2⟩
  have hs : StrictMono f := fun _ _ h ↦ g.strictMono h
  have hsurj : Function.Surjective f := by
    intro t
    have h₀ : g.symm 0 = 0 := g.injective (by rw [g.apply_symm_apply, hg0])
    have h₁ : g.symm T = T := g.injective (by rw [g.apply_symm_apply, hgT])
    refine ⟨⟨g.symm t, by simpa only [h₀] using g.symm.monotone t.2.1,
      by simpa only [h₁] using g.symm.monotone t.2.2⟩, Subtype.ext (g.apply_symm_apply _)⟩
  refine ⟨hs.orderIsoOfSurjective f hsurj, ?_, ?_⟩
  · intro t
    change |(g t : ℝ) - (t.1 : ℝ)| ≤ D
    by_cases ht : ∃ i, (t : ℝ≥0) ∈ Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := ht
      rw [hg i t hi]
      exact (he_dist i t).trans (hd i)
    · rw [hfix t (fun i hi ↦ ht ⟨i, hi⟩), sub_self, abs_zero]
      exact hD
  · intro t
    change Y (g t) = X t
    by_cases ht : ∃ i, (t : ℝ≥0) ∈ Ioo (a i) (b i)
    · obtain ⟨i, hi⟩ := ht
      have h₀ := (e i).strictMono hi.1
      have h₁ := (e i).strictMono hi.2
      rw [he_fix i (a i) (fun h ↦ lt_irrefl _ h.1)] at h₀
      rw [he_fix i (b i) (fun h ↦ lt_irrefl _ h.2)] at h₁
      have hlt : e i t < v i ↔ t.1 < u i := by
        rw [← he_jump i]
        exact (e i).strictMono.lt_iff_lt
      rw [hg i t hi, hX i t hi, hY i (e i t) ⟨h₀, h₁⟩]
      by_cases h : t.1 < u i
      · exact (ite_eq_left (hlt.mpr h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (fun he ↦ h (hlt.mp he))).trans (ite_eq_right h).symm
    · have h : ∀ i, (t : ℝ≥0) ∉ Ioo (a i) (b i) := fun i hi ↦ ht ⟨i, hi⟩
      rw [hfix t h]
      exact (hoff t t.2 h).symm

end ReactionPathTimeChange
