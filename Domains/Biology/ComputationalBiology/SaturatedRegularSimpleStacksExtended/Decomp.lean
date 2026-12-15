/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Gf

/-!
# Decomposition of saturated stacks on an interval

A saturated stack without visible vertices is a sequence of arcs, each wrapping a saturated
stack; a saturated stack is such a sequence, possibly with one group of one or two visible
vertices in the middle. This file proves these decompositions and the resulting equations for
the generating functions `gf IsN`, `gf IsS` and `gf IsNlast`.

## Main results

* `isN_iff`, `isS_iff`, `isNlast_iff`: the decompositions.
* `gf_isN_eq`, `gf_isS_eq`, `gf_isNlast_eq`: the generating-function equations.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries

/-! ### Splitting a set of arcs at a vertex -/

open Classical in
/-- **Splitting at a vertex no arc straddles.**

Source: derived here. -/
theorem split_at {a b c : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b)
    (hsep : ∀ p ∈ D, p.2 < c ∨ c ≤ p.1) :
    ∃ D₁ D₂, D₁ ⊆ box a c ∧ D₂ ⊆ box c b ∧ D = D₁ ∪ D₂ ∧
      (∀ p, p ∈ D₁ ↔ p ∈ D ∧ p.2 < c) ∧ ∀ p, p ∈ D₂ ↔ p ∈ D ∧ c ≤ p.1 := by
  refine ⟨D.filter fun p => p.2 < c, D.filter fun p => ¬ p.2 < c, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have := mem_box.mp (hD hp.1)
    exact mem_box.mpr ⟨by omega, by omega, hp.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have := mem_box.mp (hD hp.1)
    rcases hsep p hp.1 with h | h
    · exact absurd h hp.2
    · exact mem_box.mpr ⟨h, by omega, by omega⟩
  · rw [Finset.filter_union_filter_not_eq]
  · intro p
    rw [Finset.mem_filter]
  · intro p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      rcases hsep p hp with h' | h'
      · exact absurd h' h
      · exact ⟨hp, h'⟩
    · rintro ⟨hp, h⟩
      have := mem_box.mp (hD hp)
      exact ⟨hp, by omega⟩

/-- A vertex of a stack that is neither covered nor an endpoint is visible. -/
private theorem vis_of_not_free {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b)
    (h : ¬ Free D a) : ∃ m, (a, m) ∈ D ∧ a + 2 ≤ m ∧ m < b := by
  unfold Free at h
  push Not at h
  obtain ⟨p, hp, h'⟩ := h
  have hb := mem_box.mp (hD hp)
  have : p.1 = a := by
    by_contra hne
    exact absurd (show p.2 = a by tauto) (by omega)
  refine ⟨p.2, ?_, by omega, by omega⟩
  rwa [← this]

/-! ### The classes contain the empty stack on the empty interval -/

theorem base_empty (a b : ℕ) : Base a b ∅ :=
  ⟨by simp, by simp [NoCross], by simp [Simple], by
    intro u v hu hv huv fu fv
    exact _root_.Or.inr ⟨by simp [Cov], by simp [Cov]⟩⟩

theorem isN_empty_empty (a : ℕ) : IsN a a ∅ :=
  ⟨base_empty a a, fun v hv => by have := hv.1; have := hv.2.1; omega⟩

theorem isS_empty_empty (a : ℕ) : IsS a a ∅ :=
  ⟨base_empty a a, fun u _ hu _ _ => by have := hu.1; have := hu.2.1; omega⟩

theorem isNlast_empty_empty (a : ℕ) : IsNlast a a ∅ :=
  ⟨base_empty a a, fun v hv => by have := hv.1; have := hv.2.1; omega⟩

theorem isN_imp_isS {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsN a b D) : IsS a b D :=
  ⟨h.1, fun u _ hu _ _ => h.2 u hu⟩

private theorem isN_imp_isNlast {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsN a b D) : IsNlast a b D :=
  ⟨h.1, fun v hv => absurd hv (h.2 v)⟩

/-! ### Decomposition of stacks without visible vertices -/

/-- **A stack without visible vertices is a sequence of wrapped saturated stacks.**

Source: derived here. -/
theorem isN_iff (a b : ℕ) (D : Finset (ℕ × ℕ)) :
    IsN a b D ↔ Or Emp (Concat (Wrap IsS) IsN) a b D := by
  constructor
  · rintro ⟨hbase, hvis⟩
    obtain ⟨hsub, hnc, hs, hint⟩ := hbase
    rcases Nat.lt_or_ge a b with hab | hab
    swap
    · refine _root_.Or.inl ⟨hab, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := mem_box.mp (hsub hp)
      omega
    -- vertex `a` is not visible, so it carries an arc
    have hfree : ¬ Free D a := by
      intro hf
      exact hvis a ⟨le_rfl, hab, hf, not_cov_of_subset_box hsub (_root_.Or.inl le_rfl)⟩
    obtain ⟨m, hm, hm2, hmb⟩ := vis_of_not_free hsub hfree
    have hsep : ∀ p ∈ D, p.2 < m + 1 ∨ m + 1 ≤ p.1 := by
      intro q hq
      by_cases hqp : q = (a, m)
      · subst hqp
        omega
      have hd := hs q hq _ hm hqp
      have hb := mem_box.mp (hsub hq)
      simp only at hd
      rcases Nat.lt_or_ge q.1 m with h | h
      · have := hnc _ hm _ hq
        simp only at this
        omega
      · omega
    obtain ⟨D₁, D₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
    have hp₁ : (a, m) ∈ D₁ := (hmem₁ _).mpr ⟨hm, by omega⟩
    have hbases := (base_union_iff (by omega) (by omega) h₁ h₂).mp ⟨hsub, hnc, hs, hint⟩
    have herase : D₁.erase (a, m) ⊆ box (a + 1) m := by
      intro q hq
      rw [Finset.mem_erase] at hq
      have hb := mem_box.mp (h₁ hq.2)
      have hd := hs q ((hmem₁ _).mp hq.2).1 _ hm hq.1
      simp only at hd
      have hq2 : q.2 < m + 1 := ((hmem₁ _).mp hq.2).2
      exact mem_box.mpr ⟨by omega, by omega, by omega⟩
    refine _root_.Or.inr ⟨m + 1, D₁, D₂, by omega, by omega, h₁, h₂, rfl, ?_, ?_⟩
    · refine ⟨D₁.erase (a, m), by omega, herase, (Finset.insert_erase hp₁).symm, ?_⟩
      have hb : Base a (m + 1) (insert (a, m) (D₁.erase (a, m))) := by
        rw [Finset.insert_erase hp₁]
        exact hbases.1
      have := (base_insert_iff (a := a) (b := m + 1) (D := D₁.erase (a, m)) (by omega)
        herase).mp hb
      exact ⟨this.1, fun u v hu hv huv => this.2 u v hu hv huv⟩
    · refine ⟨hbases.2, fun v hv => ?_⟩
      exact hvis v ((vis_union_iff (by omega) (by omega) h₁ h₂ v).mpr (_root_.Or.inr hv))
  · rintro (⟨hba, rfl⟩ | ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hW, hN⟩)
    · exact ⟨base_empty a b, fun v hv => by have := hv.1; have := hv.2.1; omega⟩
    obtain ⟨D', hc3, hD', rfl, hS⟩ := hW
    have hb₁ : Base a c (insert (a, c - 1) D') :=
      (base_insert_iff hc3 hD').mpr ⟨hS.1, fun u v hu hv huv => hS.2 u v hu hv huv⟩
    refine ⟨(base_union_iff hac hcb h₁ h₂).mpr ⟨hb₁, hN.1⟩, fun v hv => ?_⟩
    rcases (vis_union_iff hac hcb h₁ h₂ v).mp hv with h | h
    · exact not_vis_insert hc3 v h
    · exact hN.2 v h

/-- **Strong saturation.** In a saturated stack, two free vertices two or more apart are
separated by an arc.

Source: derived here. -/
theorem isS_strong {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsS a b D) {u v : ℕ} (hu : a ≤ u)
    (hv : v < b) (huv : u + 2 ≤ v) (fu : Free D u) (fv : Free D v) : ∃ p ∈ D, Crosses p u v := by
  rcases h.1.2.2.2 u v hu hv huv fu fv with hc | ⟨cu, cv⟩
  · exact hc
  · exact absurd huv (fun hw => h.2 u v ⟨hu, by omega, fu, cu⟩ ⟨by omega, hv, fv, cv⟩ hw)

/-- **Strong saturation for stacks without visible vertices.** -/
private theorem isN_strong {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsN a b D) {u v : ℕ} (hu : a ≤ u)
    (hv : v < b) (huv : u + 2 ≤ v) (fu : Free D u) (fv : Free D v) : ∃ p ∈ D, Crosses p u v :=
  isS_strong (isN_imp_isS h) hu hv huv fu fv

/-- **Strong saturation for stacks whose last vertex may be visible.**

Source: derived here. -/
theorem isNlast_strong {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsNlast a b D) {u v : ℕ}
    (hu : a ≤ u) (hv : v < b) (huv : u + 2 ≤ v) (fu : Free D u) (fv : Free D v) :
    ∃ p ∈ D, Crosses p u v := by
  rcases h.1.2.2.2 u v hu hv huv fu fv with hc | ⟨cu, cv⟩
  · exact hc
  · have h1 := h.2 u ⟨hu, by omega, fu, cu⟩
    have h2 := h.2 v ⟨by omega, hv, fv, cv⟩
    omega

/-! ### Decomposition of saturated stacks -/

/-- **A saturated stack is a sequence of blocks with at most one group of visible vertices.**

Source: derived here. -/
theorem isS_iff (a b : ℕ) (D : Finset (ℕ × ℕ)) :
    IsS a b D ↔ Or IsN (Concat IsN (Concat (Or Pt1 Pt2) IsN)) a b D := by
  constructor
  · rintro ⟨hbase, hsat⟩
    by_cases hv : ∀ v, ¬ Vis a b D v
    · exact _root_.Or.inl ⟨hbase, hv⟩
    push Not at hv
    obtain ⟨v₀, hv₀⟩ := hv
    -- the smallest visible vertex
    obtain ⟨u, hu, humin⟩ : ∃ u, Vis a b D u ∧ ∀ w, Vis a b D w → u ≤ w := by
      classical
      have hne : ((Finset.Ico a b).filter fun v => Vis a b D v).Nonempty :=
        ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hv₀.1, hv₀.2.1⟩, hv₀⟩⟩
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ id hne
      refine ⟨u, (Finset.mem_filter.mp hu).2, fun w hw => ?_⟩
      exact hmin w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hw.1, hw.2.1⟩, hw⟩)
    obtain ⟨hsub, hnc, hs, hint⟩ := hbase
    have hau : a ≤ u := hu.1
    have hub : u < b := hu.2.1
    have hsepu : ∀ p ∈ D, p.2 < u ∨ u ≤ p.1 := by
      intro p hp
      by_contra h
      push Not at h
      have hfu := hu.2.2.1 p hp
      have hcu := hu.2.2.2
      rcases Nat.lt_or_ge p.1 u with h1 | h1
      · exact hcu ⟨p, hp, h1, by omega⟩
      · omega
    obtain ⟨D₁, Dr, h₁, hr, hDeq, hmem₁, hmemr⟩ := split_at hsub hsepu
    have hvisD : ∀ w, Vis u b Dr w → Vis a b D w := by
      intro w hw
      rw [hDeq]
      exact (vis_union_iff hau (by omega) h₁ hr w).mpr (_root_.Or.inr hw)
    have hbases := (base_union_iff hau (by omega) h₁ hr).mp (hDeq ▸ ⟨hsub, hnc, hs, hint⟩)
    have hleft : IsN a u D₁ := by
      refine ⟨hbases.1, fun w hw => ?_⟩
      have hwv : Vis a b D w := by
        rw [hDeq]
        exact (vis_union_iff hau (by omega) h₁ hr w).mpr (_root_.Or.inl hw)
      have := humin w hwv
      have := hw.2.1
      omega
    -- the group of visible vertices at `u`
    by_cases hu1 : Vis a b D (u + 1)
    · -- two visible vertices
      have hu1b : u + 1 < b := hu1.2.1
      have hsep2 : ∀ p ∈ Dr, p.2 < u + 2 ∨ u + 2 ≤ p.1 := by
        intro p hp
        have hp' := (hmemr _).mp hp
        have hf := hu1.2.2.1 p hp'.1
        have hc := hu1.2.2.2
        rcases Nat.lt_or_ge p.1 (u + 1) with h1 | h1
        · have := mem_box.mp (hr hp)
          have hcc : ¬ Cov D (u + 1) := hu1.2.2.2
          have : ¬ (p.1 < u + 1 ∧ u + 1 < p.2) := fun h => hcc ⟨p, hp'.1, h.1, h.2⟩
          omega
        · omega
      obtain ⟨Dm, D₂, hm, h₂, hDr, hmemm, hmem₂⟩ := split_at hr hsep2
      have hmempty : Dm = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := mem_box.mp (hm hp)
        have hf := hu.2.2.1 p ((hmemr _).mp ((hmemm _).mp hp).1).1
        have hf1 := hu1.2.2.1 p ((hmemr _).mp ((hmemm _).mp hp).1).1
        omega
      have hbases2 := (base_union_iff (by omega) (by omega) hm h₂).mp (hDr ▸ hbases.2)
      refine _root_.Or.inr ⟨u, D₁, Dr, hau, by omega, h₁, hr, hDeq, hleft, ?_⟩
      refine ⟨u + 2, Dm, D₂, by omega, by omega, hm, h₂, hDr,
        _root_.Or.inr ⟨rfl, hmempty⟩, ?_⟩
      refine ⟨hbases2.2, fun w hw => ?_⟩
      have hwr : Vis u b Dr w := by
        rw [hDr]
        exact (vis_union_iff (by omega) (by omega) hm h₂ w).mpr (_root_.Or.inr hw)
      exact hsat u w hu (hvisD w hwr) (by have := hw.1; omega)
    · -- one visible vertex
      have hnotu : ∀ p ∈ Dr, p.1 ≠ u := by
        intro p hp hpu
        exact (hu.2.2.1 p ((hmemr _).mp hp).1).1 hpu
      have hsep2 : ∀ p ∈ Dr, p.2 < u + 1 ∨ u + 1 ≤ p.1 := by
        intro p hp
        have := mem_box.mp (hr hp)
        have := hnotu p hp
        omega
      obtain ⟨Dm, D₂, hm, h₂, hDr, hmemm, hmem₂⟩ := split_at hr hsep2
      have hmempty' : Dm = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := mem_box.mp (hm hp)
        omega
      have hbases2 := (base_union_iff (by omega) (by omega) hm h₂).mp (hDr ▸ hbases.2)
      refine _root_.Or.inr ⟨u, D₁, Dr, hau, by omega, h₁, hr, hDeq, hleft, ?_⟩
      refine ⟨u + 1, Dm, D₂, by omega, by omega, hm, h₂, hDr,
        _root_.Or.inl ⟨rfl, hmempty'⟩, ?_⟩
      refine ⟨hbases2.2, fun w hw => ?_⟩
      have hwr : Vis u b Dr w := by
        rw [hDr]
        exact (vis_union_iff (by omega) (by omega) hm h₂ w).mpr (_root_.Or.inr hw)
      have hwv := hvisD w hwr
      rcases Nat.eq_or_lt_of_le (show u + 1 ≤ w from hw.1) with he | hlt
      · exact absurd (he ▸ hwv) hu1
      · exact hsat u w hu hwv (by omega)
  · rintro (hN | ⟨c, D₁, Dr, hac, hcb, h₁, hr, rfl, hN, hrest⟩)
    · exact isN_imp_isS hN
    obtain ⟨d, Dm, D₂, hcd, hdb, hm, h₂, rfl, hPt, hN₂⟩ := hrest
    have hbr : Base c b (Dm ∪ D₂) := by
      have hme : Dm = ∅ := by
        rcases hPt with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
      subst hme
      exact (base_union_iff hcd hdb (by simp) h₂).mpr ⟨base_empty c d, hN₂.1⟩
    refine ⟨(base_union_iff hac hcb h₁ hr).mpr ⟨hN.1, hbr⟩, fun x y hx hy hxy => ?_⟩
    have hme : Dm = ∅ := by
      rcases hPt with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    have hd : d = c + 1 ∨ d = c + 2 := by
      rcases hPt with ⟨h, -⟩ | ⟨h, -⟩
      · exact _root_.Or.inl h
      · exact _root_.Or.inr h
    -- every visible vertex lies in `[c, d)`
    have hvis : ∀ w, Vis a b (D₁ ∪ (Dm ∪ D₂)) w → c ≤ w ∧ w < d := by
      intro w hw
      rcases (vis_union_iff hac hcb h₁ hr w).mp hw with h | h
      · exact absurd h (hN.2 w)
      · rcases (vis_union_iff hcd hdb hm h₂ w).mp h with h' | h'
        · exact ⟨h'.1, h'.2.1⟩
        · exact absurd h' (hN₂.2 w)
    have hx' := hvis x hx
    have hy' := hvis y hy
    omega

/-! ### Decomposition of stacks whose last vertex may be visible -/

/-- **A stack whose only visible vertex may be the last.**

Source: derived here. -/
theorem isNlast_iff (a b : ℕ) (D : Finset (ℕ × ℕ)) :
    IsNlast a b D ↔ Or IsN (Concat IsN Pt1) a b D := by
  constructor
  · rintro ⟨hbase, hlast⟩
    by_cases hv : ∀ v, ¬ Vis a b D v
    · exact _root_.Or.inl ⟨hbase, hv⟩
    push Not at hv
    obtain ⟨u, hu⟩ := hv
    have hub : u + 1 = b := hlast u hu
    obtain ⟨hsub, hnc, hs, hint⟩ := hbase
    have hsepu : ∀ p ∈ D, p.2 < u ∨ u ≤ p.1 := by
      intro p hp
      have hf := hu.2.2.1 p hp
      have hc := hu.2.2.2
      have hb := mem_box.mp (hsub hp)
      rcases Nat.lt_or_ge p.1 u with h1 | h1
      · by_contra h
        push Not at h
        exact hc ⟨p, hp, h1, by omega⟩
      · omega
    obtain ⟨D₁, D₂, h₁, h₂, hDeq, hmem₁, hmem₂⟩ := split_at hsub hsepu
    have hempty : D₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := mem_box.mp (h₂ hp)
      omega
    have hbases := (base_union_iff hu.1 (by omega) h₁ h₂).mp (hDeq ▸ ⟨hsub, hnc, hs, hint⟩)
    refine _root_.Or.inr ⟨u, D₁, D₂, hu.1, by omega, h₁, h₂, hDeq, ⟨hbases.1, fun w hw => ?_⟩,
      ⟨by omega, hempty⟩⟩
    have : Vis a b D w := by
      rw [hDeq]
      exact (vis_union_iff hu.1 (by omega) h₁ h₂ w).mpr (_root_.Or.inl hw)
    have := hlast w this
    have := hw.2.1
    omega
  · rintro (hN | ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hN, hPt⟩)
    · exact isN_imp_isNlast hN
    obtain ⟨hb, rfl⟩ := hPt
    refine ⟨(base_union_iff hac hcb h₁ (by simp)).mpr ⟨hN.1, base_empty c b⟩, fun v hv => ?_⟩
    rcases (vis_union_iff hac hcb h₁ (by simp) v).mp hv with h | h
    · exact absurd h (hN.2 v)
    · have h1 := h.1
      have h2 := h.2.1
      omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
