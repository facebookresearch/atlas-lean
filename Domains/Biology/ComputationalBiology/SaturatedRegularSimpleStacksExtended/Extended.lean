/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Equations
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-!
# Saturated extended stacks on an interval

An extended stack on $[a, b)$ is a noncrossing set of arcs of length at least `2` in which the
two terminal vertices `a` and `b - 1` lie on at most two arcs and every other vertex on at most
one. It is saturated when no further arc can be added. `ESatC` is the class of these sets, and
`esatC_iff` characterizes saturation by the local condition `NoAdd`: every arc that could be
added by the degree and length conditions crosses an arc of the set.

The reflection $v \mapsto a + b - 1 - v$ of the interval preserves the class, which halves the
case analysis of the classification.

## Main results

* `esatC_iff_noAdd`: the local characterization of saturation.
* `reflect_esatC`: invariance under reflection.
* `cnt_refl`: a class and its reflection have the same counts.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **The capacity of a vertex: `2` at the two terminal vertices, `1` elsewhere.**

Source: derived here. -/
def capE (a b v : ℕ) : ℕ := if v = a ∨ v + 1 = b then 2 else 1

/-- **No arc can be added.** Every arc of $[a, b)$ outside `D` whose endpoints have spare
capacity crosses an arc of `D`.

Source: derived here. -/
def NoAdd (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ u v, a ≤ u → u + 2 ≤ v → v < b → (u, v) ∉ D →
    degree D u < capE a b u → degree D v < capE a b v → ∃ p ∈ D, Crosses p u v

/-- **Saturated extended stacks on an interval.**

Source: derived here. -/
def ESatC : Cls := fun a b D =>
  D ⊆ box a b ∧ NoCross D ∧ (∀ v, degree D v ≤ capE a b v) ∧ NoAdd a b D

/-! ### Degrees -/

theorem degree_eq_zero_iff {D : Finset (ℕ × ℕ)} {v : ℕ} : degree D v = 0 ↔ Free D v := by
  classical
  rw [degree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp
    have := h hp
    push Not at this
    exact ⟨fun he => this.1 he, fun he => this.2 he⟩
  · intro h p hp
    have := h p hp
    push Not
    exact ⟨this.1, this.2⟩

theorem degree_pos_of_mem {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : ℕ} (hp : p ∈ D)
    (h : p.1 = v ∨ p.2 = v) : 0 < degree D v := by
  classical
  rw [degree]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩

theorem simple_iff_degree_le_one {D : Finset (ℕ × ℕ)} :
    Simple D ↔ ∀ v, degree D v ≤ 1 := by
  classical
  constructor
  · intro h v
    rw [degree, Nat.le_one_iff_eq_zero_or_eq_one]
    rcases Finset.eq_empty_or_nonempty (D.filter fun p => p.1 = v ∨ p.2 = v) with he | ⟨p, hp⟩
    · exact _root_.Or.inl (by rw [he, Finset.card_empty])
    · refine _root_.Or.inr (Finset.card_eq_one.mpr ⟨p, ?_⟩)
      ext q
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqv⟩
        by_contra hne
        have hp' := Finset.mem_filter.mp hp
        have := h q hq p hp'.1 hne
        rcases hqv with h1 | h1 <;> rcases hp'.2 with h2 | h2 <;> omega
      · rintro rfl
        exact Finset.mem_filter.mp hp
  · intro h p hp q hq hpq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he
    · have : 2 ≤ degree D p.1 := by
        classical
        rw [degree]
        refine Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, _root_.Or.inl rfl⟩, q,
          Finset.mem_filter.mpr ⟨hq, _root_.Or.inl he.symm⟩, hpq⟩
      have := h p.1
      omega
    · have : 2 ≤ degree D p.1 := by
        classical
        rw [degree]
        refine Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, _root_.Or.inl rfl⟩, q,
          Finset.mem_filter.mpr ⟨hq, _root_.Or.inr he.symm⟩, hpq⟩
      have := h p.1
      omega
    · have : 2 ≤ degree D p.2 := by
        classical
        rw [degree]
        refine Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, _root_.Or.inr rfl⟩, q,
          Finset.mem_filter.mpr ⟨hq, _root_.Or.inl he.symm⟩, hpq⟩
      have := h p.2
      omega
    · have : 2 ≤ degree D p.2 := by
        classical
        rw [degree]
        refine Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, _root_.Or.inr rfl⟩, q,
          Finset.mem_filter.mpr ⟨hq, _root_.Or.inr he.symm⟩, hpq⟩
      have := h p.2
      omega

theorem degree_insert_self {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : ℕ} (hp : p ∉ D)
    (h : p.1 = v ∨ p.2 = v) : degree (insert p D) v = degree D v + 1 := by
  classical
  rw [degree, degree, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem
    (fun hm => hp (Finset.mem_filter.mp hm).1)]

theorem degree_insert_other {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {v : ℕ}
    (h : ¬ (p.1 = v ∨ p.2 = v)) : degree (insert p D) v = degree D v := by
  classical
  rw [degree, degree, Finset.filter_insert, ite_eq_right h]

theorem degree_le_of_subset {D E : Finset (ℕ × ℕ)} (h : D ⊆ E) (v : ℕ) :
    degree D v ≤ degree E v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-! ### Arcs at a vertex -/

/-- An arc of `D` with left endpoint `v`, when the degree of `v` is positive and no arc ends
at `v`. -/
private theorem exists_arc_left {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b)
    {v : ℕ} (hv : v ≤ a) (h : 0 < degree D v) : ∃ m, (v, m) ∈ D := by
  classical
  rw [degree, Finset.card_pos] at h
  obtain ⟨p, hp⟩ := h
  rw [Finset.mem_filter] at hp
  have hb := mem_box.mp (hD hp.1)
  refine ⟨p.2, ?_⟩
  have h1 : p.1 = v := by
    rcases hp.2 with h | h
    · exact h
    · omega
  have h2 : (v, p.2) = p := Prod.ext h1.symm rfl
  rw [h2]
  exact hp.1

/-- An arc of `D` with right endpoint `v`, when the degree of `v` is positive and no arc starts
at `v`. -/
private theorem exists_arc_right {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) {v : ℕ}
    (hv : b ≤ v + 1) (h : 0 < degree D v) : ∃ m, (m, v) ∈ D := by
  classical
  rw [degree, Finset.card_pos] at h
  obtain ⟨p, hp⟩ := h
  rw [Finset.mem_filter] at hp
  have hb := mem_box.mp (hD hp.1)
  refine ⟨p.1, ?_⟩
  have h1 : p.2 = v := by
    rcases hp.2 with h | h
    · omega
    · exact h
  have h2 : (p.1, v) = p := Prod.ext rfl h1.symm
  rw [h2]
  exact hp.1

/-! ### Reflection -/

open Classical in
/-- **The reflection of a set of arcs of $[a, b)$.**

Source: derived here. -/
noncomputable def reflect (a b : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun p => (a + b - 1 - p.2, a + b - 1 - p.1)

theorem mem_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ reflect a b D ↔ ∃ q ∈ D, p = (a + b - 1 - q.2, a + b - 1 - q.1) := by
  classical
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩

private theorem reflect_subset_box {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    reflect a b D ⊆ box a b := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp
  obtain ⟨h1, h2, h3⟩ := mem_box.mp (hD hq)
  refine mem_box.mpr ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

theorem reflect_mem {a b : ℕ} {D : Finset (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ D) :
    (a + b - 1 - q.2, a + b - 1 - q.1) ∈ reflect a b D :=
  mem_reflect.mpr ⟨q, hq, rfl⟩

theorem reflect_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    reflect a b (reflect a b D) = D := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp
    obtain ⟨r, hr, rfl⟩ := mem_reflect.mp hq
    have := mem_box.mp (hD hr)
    have he : (a + b - 1 - (a + b - 1 - r.1), a + b - 1 - (a + b - 1 - r.2)) = r :=
      Prod.ext (by simp only; omega) (by simp only; omega)
    rwa [he]
  · intro hp
    have := mem_box.mp (hD hp)
    have he : (a + b - 1 - (a + b - 1 - p.1), a + b - 1 - (a + b - 1 - p.2)) = p :=
      Prod.ext (by simp only; omega) (by simp only; omega)
    rw [← he]
    exact reflect_mem (reflect_mem hp)

private theorem card_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    (reflect a b D).card = D.card := by
  classical
  refine Finset.card_image_of_injOn fun p hp q hq he => ?_
  obtain ⟨h1, h2, h3⟩ := mem_box.mp (hD hp)
  obtain ⟨h4, h5, h6⟩ := mem_box.mp (hD hq)
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (by omega) (by omega)

private theorem noCross_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (h : NoCross D) :
    NoCross (reflect a b D) := by
  intro p hp q hq
  obtain ⟨p', hp', rfl⟩ := mem_reflect.mp hp
  obtain ⟨q', hq', rfl⟩ := mem_reflect.mp hq
  have h1 := mem_box.mp (hD hp')
  have h2 := mem_box.mp (hD hq')
  have := h q' hq' p' hp'
  simp only
  omega

theorem degree_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) {v : ℕ} (hv : v < b)
    (_hav : a ≤ v) : degree (reflect a b D) v = degree D (a + b - 1 - v) := by
  classical
  unfold degree
  refine Finset.card_bij (fun p _ => (a + b - 1 - p.2, a + b - 1 - p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp.1
    obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hq)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have he : (a + b - 1 - (a + b - 1 - q.1), a + b - 1 - (a + b - 1 - q.2)) = q :=
        Prod.ext (by simp only; omega) (by simp only; omega)
      simp only
      rw [he]
      exact hq
    · simp only at hp ⊢
      omega
  · intro p hp q hq he
    rw [Finset.mem_filter] at hp hq
    obtain ⟨p', hp', rfl⟩ := mem_reflect.mp hp.1
    obtain ⟨q', hq', rfl⟩ := mem_reflect.mp hq.1
    obtain ⟨e1, e2, e3⟩ := mem_box.mp (hD hp')
    obtain ⟨f1, f2, f3⟩ := mem_box.mp (hD hq')
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hq.1)
    refine ⟨(a + b - 1 - q.2, a + b - 1 - q.1), Finset.mem_filter.mpr ⟨reflect_mem hq.1, ?_⟩, ?_⟩
    · have := hq.2
      simp only at this ⊢
      omega
    · refine Prod.ext ?_ ?_ <;> simp only <;> omega

private theorem capE_reflect {a b v : ℕ} (hv : v < b) (hav : a ≤ v) :
    capE a b (a + b - 1 - v) = capE a b v := by
  unfold capE
  by_cases h : v = a ∨ v + 1 = b
  · rw [ite_eq_left (show a + b - 1 - v = a ∨ a + b - 1 - v + 1 = b by omega), ite_eq_left h]
  · rw [ite_eq_right (show ¬(a + b - 1 - v = a ∨ a + b - 1 - v + 1 = b) by omega), ite_eq_right h]

private theorem crosses_reflect {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) {u v : ℕ}
    (_hu : a ≤ u) (hv : v < b) :
    (∃ p ∈ reflect a b D, Crosses p (a + b - 1 - v) (a + b - 1 - u)) ↔
      ∃ p ∈ D, Crosses p u v := by
  constructor
  · rintro ⟨p, hp, hc⟩
    obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp
    have := mem_box.mp (hD hq)
    refine ⟨q, hq, ?_⟩
    unfold Crosses at hc ⊢
    simp only at hc
    omega
  · rintro ⟨q, hq, hc⟩
    have := mem_box.mp (hD hq)
    refine ⟨_, reflect_mem hq, ?_⟩
    unfold Crosses at hc ⊢
    simp only
    omega

/-- **Reflection preserves saturated extended stacks.**

Source: derived here. -/
theorem reflect_esatC {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : ESatC a b D) :
    ESatC a b (reflect a b D) := by
  obtain ⟨hsub, hnc, hdeg, hadd⟩ := h
  refine ⟨reflect_subset_box hsub, noCross_reflect hsub hnc, fun v => ?_, ?_⟩
  · by_cases hv : a ≤ v ∧ v < b
    · rw [degree_reflect hsub hv.2 hv.1, ← capE_reflect hv.2 hv.1]
      exact hdeg _
    · have h0 : degree (reflect a b D) v = 0 := by
        rw [degree_eq_zero_iff]
        intro p hp
        obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp
        have := mem_box.mp (hsub hq)
        simp only
        omega
      rw [h0]
      exact Nat.zero_le _
  · intro u v hu huv hvb hnotmem hdu hdv
    have hu' : a ≤ a + b - 1 - v := by omega
    have hv' : a + b - 1 - u < b := by omega
    rw [degree_reflect hsub (show u < b by omega) hu] at hdu
    rw [degree_reflect hsub hvb (show a ≤ v by omega)] at hdv
    have hdu' : degree D (a + b - 1 - u) < capE a b (a + b - 1 - u) := by
      rw [capE_reflect (show u < b by omega) hu]
      exact hdu
    have hdv' : degree D (a + b - 1 - v) < capE a b (a + b - 1 - v) := by
      rw [capE_reflect hvb (show a ≤ v by omega)]
      exact hdv
    have hnot' : (a + b - 1 - v, a + b - 1 - u) ∉ D := by
      intro hmem
      apply hnotmem
      have he : (a + b - 1 - (a + b - 1 - u), a + b - 1 - (a + b - 1 - v)) = (u, v) :=
        Prod.ext (by simp only; omega) (by simp only; omega)
      rw [← he]
      exact reflect_mem hmem
    have := hadd (a + b - 1 - v) (a + b - 1 - u) hu' (by omega) hv' hnot' hdv' hdu'
    have hcr := (crosses_reflect (u := a + b - 1 - v) (v := a + b - 1 - u) hsub hu' hv').mpr this
    have he1 : a + b - 1 - (a + b - 1 - u) = u := by omega
    have he2 : a + b - 1 - (a + b - 1 - v) = v := by omega
    rw [he1, he2] at hcr
    exact hcr

/-- **The reflection of a class.**

Source: derived here. -/
def Refl (P : Cls) : Cls := fun a b D => P a b (reflect a b D)

open Classical in
/-- **A class and its reflection have the same counts.**

Source: derived here. -/
theorem cnt_refl (P : Cls) (a b k : ℕ) : cnt (Refl P) a b k = cnt P a b k := by
  unfold cnt
  refine Finset.card_bij (fun D _ => reflect a b D) ?_ ?_ ?_
  · intro D hD
    rw [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
    exact ⟨reflect_subset_box hD.1, hD.2.1, by rw [card_reflect hD.1, hD.2.2]⟩
  · intro D hD E hE he
    rw [Finset.mem_filter, Finset.mem_powerset] at hD hE
    rw [← reflect_reflect hD.1, ← reflect_reflect hE.1, he]
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    refine ⟨reflect a b E, ?_, by rw [reflect_reflect hE.1]⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨reflect_subset_box hE.1, ?_, by rw [card_reflect hE.1, hE.2.2]⟩
    unfold Refl
    rw [reflect_reflect hE.1]
    exact hE.2.1

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
