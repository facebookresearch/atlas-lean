/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.LeftPeel

/-!
# The degrees at the terminals of each primary component type

Each of the six types is recognized by the degrees of the two terminal vertices and by whether
the arc joining them is present: $(2,0)$ without, $(2,1)$ with, $(2,1)$ without, $(1,1)$ with,
$(2,2)$ with and $(2,2)$ without. The three reflected types have the two degrees exchanged, so
the nine classes are pairwise disjoint.

## Main results

* `famA1_sig`, ..., `famA6_sig`: the signatures.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- The arcs of a right tail start at or after the left end, and none of them is the arc
spanning the whole interval. -/
private theorem rtail_degrees {c b : ℕ} {E : Finset (ℕ × ℕ)} (hcb : c < b) (h : RTail c b E) :
    E ⊆ box c b ∧ (degree E (b - 1) = 0 ∨ degree E (b - 1) = 1 ∨ degree E (b - 1) = 2) := by
  have hR : RSatC c b E := (rsatC_iff hcb E).mpr h
  refine ⟨hR.1, ?_⟩
  have := hR.2.2.1 (b - 1)
  rw [capR, ite_eq_left (by omega)] at this
  omega

/-- **Type $A_1$.**

Source: derived here. -/
theorem famA1_sig {a b : ℕ} (_hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA1 a b D) :
    degree D a = 2 ∧ degree D (b - 1) = 0 ∧ (a, b - 1) ∉ D := by
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hL, hT⟩ := h
  obtain ⟨hac3, hsub₁, hnc₁, hs₁, hcl₁, hvis₁, hdega, hdeg₁, hmem₁⟩ := leftTwo_props hL
  obtain ⟨w, E₁, E₂, g1, g2, g3, g4, rfl, hN, hPt⟩ := hT
  have hPt' : Pt1 w b E₂ ∨ Pt2 w b E₂ := hPt
  have hE₂ : E₂ = ∅ := by
    rcases hPt' with ⟨-, he⟩ | ⟨-, he⟩ <;> exact he
  have hwb : b = w + 1 ∨ b = w + 2 := by
    rcases hPt' with ⟨he, -⟩ | ⟨he, -⟩
    · exact _root_.Or.inl he
    · exact _root_.Or.inr he
  subst hE₂
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hbE : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < w := fun p hp => mem_box.mp (g3 hp)
  have hun : ∀ v, degree (D₁ ∪ (E₁ ∪ ∅)) v = degree D₁ v + degree (E₁ ∪ ∅) v :=
    degree_union h₁ h₂
  have hun2 : ∀ v, degree (E₁ ∪ ∅) v = degree E₁ v + degree ∅ v := degree_union g3 g4
  refine ⟨?_, ?_, ?_⟩
  · have hz : degree (E₁ ∪ ∅) a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      rw [Finset.union_empty] at hp
      have := hbE p hp
      constructor <;> omega
    rw [hun a, hz, hdega]
  · have hz1 : degree D₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₁ p hp
      constructor <;> omega
    have hz2 : degree (E₁ ∪ ∅) (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      rw [Finset.union_empty] at hp
      have := hbE p hp
      constructor <;> omega
    rw [hun (b - 1), hz1, hz2]
  · intro hm
    rcases Finset.mem_union.mp hm with hm' | hm'
    · have := hb₁ _ hm'
      simp only at this
      omega
    · rw [Finset.union_empty] at hm'
      have := hbE _ hm'
      simp only at this
      omega

/-- **Type $A_2$.**

Source: derived here. -/
theorem famA2_sig {a b : ℕ} (_hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA2 a b D) :
    degree D a = 2 ∧ degree D (b - 1) = 1 ∧ (a, b - 1) ∈ D := by
  obtain ⟨Y, hab3, hY, rfl, hcon⟩ := h
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hBlk, hNl⟩ := hcon
  obtain ⟨hc3, hcmem, -⟩ := blk_bounds hBlk
  have hN₁ : IsN a c D₁ := blk_isN hBlk
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hb₂ : ∀ p ∈ D₂, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 := fun p hp => mem_box.mp (h₂ hp)
  have hnotY : (a, b - 1) ∉ D₁ ∪ D₂ := by
    intro hm
    have := mem_box.mp (hY hm)
    simp only at this
    omega
  have hun : ∀ v, degree (D₁ ∪ D₂) v = degree D₁ v + degree D₂ v := degree_union h₁ h₂
  refine ⟨?_, ?_, Finset.mem_insert_self _ _⟩
  · have hd1 : degree D₁ a = 1 := by
      have hle : degree D₁ a ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 a
      have hpos : 0 < degree D₁ a :=
        degree_pos_of_mem (D := D₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
      omega
    have hd2 : degree D₂ a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₂ p hp
      constructor <;> omega
    rw [degree_insert_self hnotY (_root_.Or.inl rfl), hun a, hd1, hd2]
  · have hd1 : degree D₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₁ p hp
      constructor <;> omega
    have hd2 : degree D₂ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₂ p hp
      constructor <;> omega
    rw [degree_insert_self hnotY (_root_.Or.inr rfl), hun (b - 1), hd1, hd2]

/-- **Type $A_3$.**

Source: derived here. -/
theorem famA3_sig {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA3 a b D) :
    degree D a = 2 ∧ degree D (b - 1) = 1 ∧ (a, b - 1) ∉ D := by
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hL, hT⟩ := h
  obtain ⟨hac3, hsub₁, hnc₁, hs₁, hcl₁, hvis₁, hdega, hdeg₁, hmem₁⟩ := leftTwo_props hL
  obtain ⟨r, E₁, E₂, g1, g2, g3, g4, rfl, hN, hW⟩ := hT
  obtain ⟨Z, hr3, hZ, rfl, hNl⟩ := hW
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hbE : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < r := fun p hp => mem_box.mp (g3 hp)
  have hbZ : ∀ p ∈ Z, r + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 := fun p hp => mem_box.mp (hZ hp)
  have hnotZ : (r, b - 1) ∉ Z := by
    intro hm
    have := hbZ _ hm
    simp only at this
    omega
  have hun : ∀ v, degree (D₁ ∪ (E₁ ∪ insert (r, b - 1) Z)) v =
      degree D₁ v + degree (E₁ ∪ insert (r, b - 1) Z) v := degree_union h₁ h₂
  have hun2 : ∀ v, degree (E₁ ∪ insert (r, b - 1) Z) v =
      degree E₁ v + degree (insert (r, b - 1) Z) v := degree_union g3 g4
  refine ⟨?_, ?_, ?_⟩
  · have hz : degree (E₁ ∪ insert (r, b - 1) Z) a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      rcases Finset.mem_union.mp hp with hp' | hp'
      · have := hbE p hp'
        constructor <;> omega
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · constructor <;> (simp only; omega)
        · have := hbZ p hp''
          constructor <;> omega
    rw [hun a, hz, hdega]
  · have hz1 : degree D₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₁ p hp
      constructor <;> omega
    have hzE : degree E₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hbE p hp
      constructor <;> omega
    have hzZ : degree Z (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hbZ p hp
      constructor <;> omega
    rw [hun (b - 1), hun2 (b - 1), hzE, hz1, degree_insert_self hnotZ (_root_.Or.inr rfl)]
    simp only
    omega
  · intro hm
    rcases Finset.mem_union.mp hm with hm' | hm'
    · have := hb₁ _ hm'
      simp only at this
      omega
    rcases Finset.mem_union.mp hm' with hm'' | hm''
    · have := hbE _ hm''
      simp only at this
      omega
    rcases Finset.mem_insert.mp hm'' with he | hm'''
    · simp only [Prod.mk.injEq] at he
      omega
    · have := hbZ _ hm'''
      simp only at this
      omega

/-- **Type $A_4$.**

Source: derived here. -/
theorem famA4_sig {a b : ℕ} (_hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA4 a b D) :
    degree D a = 1 ∧ degree D (b - 1) = 1 ∧ (a, b - 1) ∈ D := by
  obtain ⟨Z, hab3, hZ, rfl, hN⟩ := h
  have hbZ : ∀ p ∈ Z, a + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 := fun p hp => mem_box.mp (hZ hp)
  have hnotZ : (a, b - 1) ∉ Z := by
    intro hm
    have := hbZ _ hm
    simp only at this
    omega
  have hz1 : degree Z a = 0 := by
    rw [degree_eq_zero_iff]
    intro p hp
    have := hbZ p hp
    constructor <;> omega
  have hz2 : degree Z (b - 1) = 0 := by
    rw [degree_eq_zero_iff]
    intro p hp
    have := hbZ p hp
    constructor <;> omega
  refine ⟨?_, ?_, Finset.mem_insert_self _ _⟩
  · rw [degree_insert_self hnotZ (_root_.Or.inl rfl), hz1]
  · rw [degree_insert_self hnotZ (_root_.Or.inr rfl), hz2]

/-- **Type $A_5$.**

Source: derived here. -/
theorem famA5_sig {a b : ℕ} (_hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA5 a b D) :
    degree D a = 2 ∧ degree D (b - 1) = 2 ∧ (a, b - 1) ∈ D := by
  obtain ⟨Y, hab3, hY, hnotY, rfl, hcon⟩ := h
  obtain ⟨c, Y₁, R, h1c, hcb, g₁, gR, rfl, hBlk₁, hconR⟩ := hcon
  obtain ⟨d, Y₂, Y₃, hcd, hdb, g₂, g₃, rfl, hS₂, hBlk₃⟩ := hconR
  obtain ⟨hc3, hcmem, -⟩ := blk_bounds hBlk₁
  obtain ⟨hd3, hdmem, -⟩ := blk_bounds hBlk₃
  have hN₁ : IsN a c Y₁ := blk_isN hBlk₁
  have hN₃ : IsN d b Y₃ := blk_isN hBlk₃
  have hb₁ : ∀ r ∈ Y₁, a ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < c := fun r hr => mem_box.mp (g₁ hr)
  have hb₂ : ∀ r ∈ Y₂, c ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < d := fun r hr => mem_box.mp (g₂ hr)
  have hb₃ : ∀ r ∈ Y₃, d ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < b := fun r hr => mem_box.mp (g₃ hr)
  have hun : ∀ v, degree (Y₁ ∪ (Y₂ ∪ Y₃)) v = degree Y₁ v + degree (Y₂ ∪ Y₃) v :=
    degree_union g₁ gR
  have hun2 : ∀ v, degree (Y₂ ∪ Y₃) v = degree Y₂ v + degree Y₃ v := degree_union g₂ g₃
  refine ⟨?_, ?_, Finset.mem_insert_self _ _⟩
  · have hd1 : degree Y₁ a = 1 := by
      have hle : degree Y₁ a ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 a
      have hpos : 0 < degree Y₁ a :=
        degree_pos_of_mem (D := Y₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
      omega
    have hz2 : degree Y₂ a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₂ p hp
      constructor <;> omega
    have hz3 : degree Y₃ a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₃ p hp
      constructor <;> omega
    rw [degree_insert_self hnotY (_root_.Or.inl rfl), hun a, hun2 a, hd1, hz2, hz3]
  · have hz1 : degree Y₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₁ p hp
      constructor <;> omega
    have hz2 : degree Y₂ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₂ p hp
      constructor <;> omega
    have hd3 : degree Y₃ (b - 1) = 1 := by
      have hle : degree Y₃ (b - 1) ≤ 1 := simple_iff_degree_le_one.mp hN₃.1.2.2.1 (b - 1)
      have hpos : 0 < degree Y₃ (b - 1) :=
        degree_pos_of_mem (D := Y₃) (p := (d, b - 1)) hdmem (_root_.Or.inr rfl)
      omega
    rw [degree_insert_self hnotY (_root_.Or.inr rfl), hun (b - 1), hun2 (b - 1), hz1, hz2, hd3]

/-- **Type $A_6$.**

Source: derived here. -/
theorem famA6_sig {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA6 a b D) :
    degree D a = 2 ∧ degree D (b - 1) = 2 ∧ (a, b - 1) ∉ D := by
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hL, hT⟩ := h
  obtain ⟨hac3, hsub₁, hnc₁, hs₁, hcl₁, hvis₁, hdega, hdeg₁, hmem₁⟩ := leftTwo_props hL
  obtain ⟨r, E₁, E₂, g1, g2, g3, g4, rfl, hS, hW⟩ := hT
  obtain ⟨Y, hr3, hY, rfl, hcon⟩ := hW
  obtain ⟨s, F₁, F₂, k1, k2, k3, k4, rfl, hS', hBlk⟩ := hcon
  obtain ⟨hs3, hsmem, -⟩ := blk_bounds hBlk
  have hN₂ : IsN s b F₂ := blk_isN hBlk
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hbE : ∀ p ∈ E₁, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < r := fun p hp => mem_box.mp (g3 hp)
  have hbF₁ : ∀ p ∈ F₁, r + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < s := fun p hp => mem_box.mp (k3 hp)
  have hbF₂ : ∀ p ∈ F₂, s ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := fun p hp => mem_box.mp (k4 hp)
  have hnotY : (r, b - 1) ∉ F₁ ∪ F₂ := by
    intro hm
    have := mem_box.mp (hY hm)
    simp only at this
    omega
  have hunF : ∀ v, degree (F₁ ∪ F₂) v = degree F₁ v + degree F₂ v := degree_union k3 k4
  have hun2 : ∀ v, degree (E₁ ∪ insert (r, b - 1) (F₁ ∪ F₂)) v =
      degree E₁ v + degree (insert (r, b - 1) (F₁ ∪ F₂)) v := degree_union g3 g4
  have hun : ∀ v, degree (D₁ ∪ (E₁ ∪ insert (r, b - 1) (F₁ ∪ F₂))) v =
      degree D₁ v + degree (E₁ ∪ insert (r, b - 1) (F₁ ∪ F₂)) v := degree_union h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · have hz : degree (E₁ ∪ insert (r, b - 1) (F₁ ∪ F₂)) a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      rcases Finset.mem_union.mp hp with hp' | hp'
      · have := hbE p hp'
        constructor <;> omega
      rcases Finset.mem_insert.mp hp' with rfl | hp''
      · constructor <;> (simp only; omega)
      rcases Finset.mem_union.mp hp'' with hp3 | hp3
      · have := hbF₁ p hp3
        constructor <;> omega
      · have := hbF₂ p hp3
        constructor <;> omega
    rw [hun a, hz, hdega]
  · have hz1 : degree D₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₁ p hp
      constructor <;> omega
    have hzE : degree E₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hbE p hp
      constructor <;> omega
    have hzF₁ : degree F₁ (b - 1) = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hbF₁ p hp
      constructor <;> omega
    have hdF₂ : degree F₂ (b - 1) = 1 := by
      have hle : degree F₂ (b - 1) ≤ 1 := simple_iff_degree_le_one.mp hN₂.1.2.2.1 (b - 1)
      have hpos : 0 < degree F₂ (b - 1) :=
        degree_pos_of_mem (D := F₂) (p := (s, b - 1)) hsmem (_root_.Or.inr rfl)
      omega
    rw [hun (b - 1), hun2 (b - 1), hz1, hzE,
      degree_insert_self hnotY (_root_.Or.inr rfl), hunF (b - 1), hzF₁, hdF₂]
  · intro hm
    rcases Finset.mem_union.mp hm with hm' | hm'
    · have := hb₁ _ hm'
      simp only at this
      omega
    rcases Finset.mem_union.mp hm' with hm'' | hm''
    · have := hbE _ hm''
      simp only at this
      omega
    rcases Finset.mem_insert.mp hm'' with he | hm3
    · simp only [Prod.mk.injEq] at he
      omega
    rcases Finset.mem_union.mp hm3 with hm4 | hm4
    · have := hbF₁ _ hm4
      simp only at this
      omega
    · have := hbF₂ _ hm4
      simp only at this
      omega

/-! ### Reflection -/

theorem reflect_span {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hab : 1 ≤ b) :
    (a, b - 1) ∈ reflect a b D ↔ (a, b - 1) ∈ D := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_reflect.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := mem_box.mp (hD hq)
    have : q = (a, b - 1) := Prod.ext (by omega) (by omega)
    rwa [this] at hq
  · intro h
    have := reflect_mem (a := a) (b := b) h
    simp only at this
    have he : (a + b - 1 - (b - 1), a + b - 1 - a) = (a, b - 1) := by
      have := mem_box.mp (hD h)
      simp only at this
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    rwa [he] at this

theorem reflect_degree_left {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hab : a < b) :
    degree (reflect a b D) a = degree D (b - 1) := by
  rw [degree_reflect hD (by omega) le_rfl]
  congr 1
  omega

theorem reflect_degree_right {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hab : a < b) :
    degree (reflect a b D) (b - 1) = degree D a := by
  rw [degree_reflect hD (by omega) (by omega)]
  congr 1
  omega

/-! ### The classification -/

/-- **The nine primary component types.** A set of arcs on $[a, b)$ with $b \ge a + 6$ is a
saturated extended stack if and only if it has one of the six types of Guo, Jin, Sun and Weng
or is the reflection of one of the first three.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), §4, Table 2, and §5, equation (5.1). -/
theorem esatC_iff {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    ESatC a b D ↔ (FamA1 a b D ∨ Refl FamA1 a b D ∨ FamA2 a b D ∨ Refl FamA2 a b D ∨
      FamA3 a b D ∨ Refl FamA3 a b D ∨ FamA4 a b D ∨ FamA5 a b D ∨ FamA6 a b D) := by
  have hrefl : reflect a b (reflect a b D) = D := reflect_reflect hD
  constructor
  · intro h
    have hdega : degree D a ≤ 2 := by
      have := h.2.2.1 a
      rwa [capE_left] at this
    have hdegb : degree D (b - 1) ≤ 2 := by
      have := h.2.2.1 (b - 1)
      rwa [capE_right (by omega)] at this
    have hR : ESatC a b (reflect a b D) := reflect_esatC h
    have hda' : degree (reflect a b D) a = degree D (b - 1) := reflect_degree_left hD (by omega)
    have hdb' : degree (reflect a b D) (b - 1) = degree D a := reflect_degree_right hD (by omega)
    have hspan' : (a, b - 1) ∈ reflect a b D ↔ (a, b - 1) ∈ D := reflect_span hD (by omega)
    by_cases hspan : (a, b - 1) ∈ D
    · have h1 : 0 < degree D a :=
        degree_pos_of_mem (D := D) (p := (a, b - 1)) hspan (_root_.Or.inl rfl)
      have h2 : 0 < degree D (b - 1) :=
        degree_pos_of_mem (D := D) (p := (a, b - 1)) hspan (_root_.Or.inr rfl)
      by_cases hda2 : degree D a = 2
      · by_cases hdb2 : degree D (b - 1) = 2
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
            (_root_.Or.inr (_root_.Or.inr (_root_.Or.inl
              (famA5_of hab h hda2 hdb2 hspan))))))))
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inl
            (famA2_of hab h hda2 (by omega) hspan)))
      · by_cases hdb2 : degree D (b - 1) = 2
        · -- reflect to put the two arcs at the left terminal
          refine _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inl ?_)))
          exact famA2_of hab hR (by omega) (by omega) (hspan'.mpr hspan)
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
            (_root_.Or.inr (_root_.Or.inl (famA4_of hab h (by omega) (by omega))))))))
    · -- no arc joins the terminals
      have hnot11 : ¬ (degree D a ≤ 1 ∧ degree D (b - 1) ≤ 1) := by
        rintro ⟨h1, h2⟩
        exact hspan (((esatC_iff_local (by omega) D).mp h).2.2.2.2.2.2.2 h1 h2)
      by_cases hda2 : degree D a = 2
      · have hc0 := leftTwo_rtail_of_esatC hab h hda2 hspan
        have hc : Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
            (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b D := hc0
        rw [concat_or] at hc
        rcases hc with hc | hc
        · exact _root_.Or.inl hc
        rw [concat_or] at hc
        rcases hc with hc | hc
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inl hc))))
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
            (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr hc)))))))
      · have hdb2 : degree D (b - 1) = 2 := by omega
        have hspanR : (a, b - 1) ∉ reflect a b D := fun hm => hspan (hspan'.mp hm)
        have hc0 := leftTwo_rtail_of_esatC hab hR (by omega) hspanR
        have hc : Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
            (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b (reflect a b D) := hc0
        rw [concat_or] at hc
        rcases hc with hc | hc
        · exact _root_.Or.inr (_root_.Or.inl hc)
        rw [concat_or] at hc
        rcases hc with hc | hc
        · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
            (_root_.Or.inl hc)))))
        · -- the reflected stack cannot have two arcs at its right terminal
          exfalso
          obtain ⟨-, hsig, -⟩ := famA6_sig hab hc
          omega
  · -- every type is saturated
    have hreflE : ∀ E : Finset (ℕ × ℕ), ESatC a b (reflect a b D) → ESatC a b D := by
      intro E h
      have := reflect_esatC h
      rwa [hrefl] at this
    rintro (h | h | h | h | h | h | h | h | h)
    · refine esatC_of_leftTwo_rtail hab ?_
      change Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
        (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b D
      rw [concat_or]
      exact _root_.Or.inl h
    · refine hreflE D (esatC_of_leftTwo_rtail hab ?_)
      change Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
        (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b (reflect a b D)
      rw [concat_or]
      exact _root_.Or.inl h
    · exact famA2_esatC hab h
    · exact hreflE D (famA2_esatC hab h)
    · refine esatC_of_leftTwo_rtail hab ?_
      change Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
        (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b D
      rw [concat_or]
      refine _root_.Or.inr ?_
      rw [concat_or]
      exact _root_.Or.inl h
    · refine hreflE D (esatC_of_leftTwo_rtail hab ?_)
      change Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
        (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b (reflect a b D)
      rw [concat_or]
      refine _root_.Or.inr ?_
      rw [concat_or]
      exact _root_.Or.inl h
    · exact famA4_esatC hab h
    · exact famA5_esatC hab h
    · refine esatC_of_leftTwo_rtail hab ?_
      change Concat LeftTwo (Or (Concat IsN (Or Pt1 Pt2))
        (Or (Concat IsN (Wrap IsNlast)) (Concat IsS RightTwo))) a b D
      rw [concat_or]
      refine _root_.Or.inr ?_
      rw [concat_or]
      exact _root_.Or.inr h

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
