/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Saturated stacks on an interval

An ordinary 2-regular simple stack on the half-open interval $[a, b)$ of natural numbers is a set
of arcs $(i, j)$ with $a \le i$, $i + 2 \le j < b$, no two of which cross or share an endpoint.
A vertex is *free* when no arc ends at it, *covered* when an arc passes over it, and *visible*
when it is free and not covered. The stack is *internally saturated* (`IntSat`) when every two
free vertices at distance at least `2` are separated by an arc, unless both are visible: these
are exactly the pairs that the faces strictly inside arcs would allow to be joined.

This file proves how these notions behave under concatenation of intervals and under wrapping
an interval in an arc.

## Main results

* `base_union_iff`, `vis_union_iff`: concatenation.
* `base_insert_iff`, `not_vis_insert`: wrapping in an arc.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

/-- **The arcs of length at least `2` inside the half-open interval $[a, b)$.**

Source: derived here. -/
def box (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico a b) ×ˢ (Finset.Ico a b)).filter fun p => p.1 + 2 ≤ p.2

theorem mem_box {a b : ℕ} {p : ℕ × ℕ} : p ∈ box a b ↔ a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := by
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  omega

/-- **No two arcs of `D` cross.**

Source: derived here. -/
def NoCross (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- **No two distinct arcs of `D` share an endpoint.**

Source: derived here. -/
def Simple (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- **The vertex `v` is an endpoint of no arc of `D`.**

Source: derived here. -/
def Free (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∀ p ∈ D, p.1 ≠ v ∧ p.2 ≠ v

/-- **Some arc of `D` passes over the vertex `v`.**

Source: derived here. -/
def Cov (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∃ p ∈ D, p.1 < v ∧ v < p.2

/-- **The arc `p` crosses the arc $(u, v)$.**

Source: derived here. -/
def Crosses (p : ℕ × ℕ) (u v : ℕ) : Prop :=
  (p.1 < u ∧ u < p.2 ∧ p.2 < v) ∨ (u < p.1 ∧ p.1 < v ∧ v < p.2)

/-- **The vertex `v` of $[a, b)$ is free and not covered.**

Source: derived here. -/
def Vis (a b : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop := a ≤ v ∧ v < b ∧ Free D v ∧ ¬ Cov D v

/-- **Two free vertices of $[a, b)$ at distance at least `2` are separated by an arc of `D` unless
both are visible.**

Source: derived here. -/
def IntSat (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ u v, a ≤ u → v < b → u + 2 ≤ v → Free D u → Free D v →
    (∃ p ∈ D, Crosses p u v) ∨ (¬ Cov D u ∧ ¬ Cov D v)

/-- **An internally saturated 2-regular simple stack on $[a, b)$.**

Source: derived here. -/
def Base (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ box a b ∧ NoCross D ∧ Simple D ∧ IntSat a b D

theorem free_union {D₁ D₂ : Finset (ℕ × ℕ)} {v : ℕ} :
    Free (D₁ ∪ D₂) v ↔ Free D₁ v ∧ Free D₂ v := by
  simp only [Free, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem cov_union {D₁ D₂ : Finset (ℕ × ℕ)} {v : ℕ} :
    Cov (D₁ ∪ D₂) v ↔ Cov D₁ v ∨ Cov D₂ v := by
  simp only [Cov, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Or.inl hp, h⟩
    · exact ⟨p, Or.inr hp, h⟩

theorem free_of_subset_box_of_lt {D : Finset (ℕ × ℕ)} {a b v : ℕ} (hD : D ⊆ box a b)
    (hv : v < a ∨ b ≤ v) : Free D v := by
  intro p hp
  have := mem_box.mp (hD hp)
  omega

theorem not_cov_of_subset_box {D : Finset (ℕ × ℕ)} {a b v : ℕ} (hD : D ⊆ box a b)
    (hv : v ≤ a ∨ b ≤ v + 1) : ¬ Cov D v := by
  rintro ⟨p, hp, h⟩
  have := mem_box.mp (hD hp)
  omega

theorem NoCross.mono {D E : Finset (ℕ × ℕ)} (h : NoCross E) (hDE : D ⊆ E) : NoCross D :=
  fun p hp q hq => h p (hDE hp) q (hDE hq)

theorem Simple.mono {D E : Finset (ℕ × ℕ)} (h : Simple E) (hDE : D ⊆ E) : Simple D :=
  fun p hp q hq => h p (hDE hp) q (hDE hq)

section Concat

variable {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}

/-- **Internal saturation of a concatenation.**

Source: derived here. -/
theorem base_union_iff (hac : a ≤ c) (hcb : c ≤ b) (h₁ : D₁ ⊆ box a c) (h₂ : D₂ ⊆ box c b) :
    Base a b (D₁ ∪ D₂) ↔ Base a c D₁ ∧ Base c b D₂ := by
  have m1 : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have m2 : ∀ p ∈ D₂, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := fun p hp => mem_box.mp (h₂ hp)
  constructor
  · rintro ⟨hsub, hnc, hs, hint⟩
    refine ⟨⟨h₁, hnc.mono Finset.subset_union_left, hs.mono Finset.subset_union_left, ?_⟩,
      ⟨h₂, hnc.mono Finset.subset_union_right, hs.mono Finset.subset_union_right, ?_⟩⟩
    · intro u v hu hv huv fu fv
      have fu' : Free (D₁ ∪ D₂) u :=
        free_union.mpr ⟨fu, free_of_subset_box_of_lt h₂ (Or.inl (by omega))⟩
      have fv' : Free (D₁ ∪ D₂) v :=
        free_union.mpr ⟨fv, free_of_subset_box_of_lt h₂ (Or.inl (by omega))⟩
      rcases hint u v hu (by omega) huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact Or.inl ⟨p, hp, hc⟩
        · have := m2 p hp
          unfold Crosses at hc
          omega
      · exact Or.inr ⟨fun h => cu (cov_union.mpr (Or.inl h)),
          fun h => cv (cov_union.mpr (Or.inl h))⟩
    · intro u v hu hv huv fu fv
      have fu' : Free (D₁ ∪ D₂) u :=
        free_union.mpr ⟨free_of_subset_box_of_lt h₁ (Or.inr (by omega)), fu⟩
      have fv' : Free (D₁ ∪ D₂) v :=
        free_union.mpr ⟨free_of_subset_box_of_lt h₁ (Or.inr (by omega)), fv⟩
      rcases hint u v (by omega) hv huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        · have := m1 p hp
          unfold Crosses at hc
          omega
        · exact Or.inl ⟨p, hp, hc⟩
      · exact Or.inr ⟨fun h => cu (cov_union.mpr (Or.inr h)),
          fun h => cv (cov_union.mpr (Or.inr h))⟩
  · rintro ⟨⟨-, nc1, s1, i1⟩, ⟨-, nc2, s2, i2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have := m1 p hp
        exact mem_box.mpr (by omega)
      · have := m2 p hp
        exact mem_box.mpr (by omega)
    · intro p hp q hq
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
      · exact nc1 p hp q hq
      · have := m1 p hp
        have := m2 q hq
        omega
      · have := m2 p hp
        have := m1 q hq
        omega
      · exact nc2 p hp q hq
    · intro p hp q hq hpq
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
      · exact s1 p hp q hq hpq
      · have := m1 p hp
        have := m2 q hq
        omega
      · have := m2 p hp
        have := m1 q hq
        omega
      · exact s2 p hp q hq hpq
    · intro u v hu hv huv fu fv
      obtain ⟨fu1, fu2⟩ := free_union.mp fu
      obtain ⟨fv1, fv2⟩ := free_union.mp fv
      by_cases hvc : v < c
      · rcases i1 u v hu hvc huv fu1 fv1 with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
        · exact Or.inl ⟨p, Finset.mem_union_left _ hp, hc⟩
        · refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
          · rcases cov_union.mp h with h | h
            · exact cu h
            · exact not_cov_of_subset_box h₂ (Or.inl (by omega)) h
          · rcases cov_union.mp h with h | h
            · exact cv h
            · exact not_cov_of_subset_box h₂ (Or.inl (by omega)) h
      by_cases huc : c ≤ u
      · rcases i2 u v huc hv huv fu2 fv2 with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
        · exact Or.inl ⟨p, Finset.mem_union_right _ hp, hc⟩
        · refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
          · rcases cov_union.mp h with h | h
            · exact not_cov_of_subset_box h₁ (Or.inr (by omega)) h
            · exact cu h
          · rcases cov_union.mp h with h | h
            · exact not_cov_of_subset_box h₁ (Or.inr (by omega)) h
            · exact cv h
      -- `u < c ≤ v`
      by_cases cu : Cov D₁ u
      · obtain ⟨p, hp, hpu⟩ := cu
        have := m1 p hp
        exact Or.inl ⟨p, Finset.mem_union_left _ hp, Or.inl ⟨hpu.1, hpu.2, by omega⟩⟩
      by_cases cv : Cov D₂ v
      · obtain ⟨p, hp, hpv⟩ := cv
        have := m2 p hp
        exact Or.inl ⟨p, Finset.mem_union_right _ hp, Or.inr ⟨by omega, hpv.1, hpv.2⟩⟩
      refine Or.inr ⟨fun h => ?_, fun h => ?_⟩
      · rcases cov_union.mp h with h | h
        · exact cu h
        · exact not_cov_of_subset_box h₂ (Or.inl (by omega)) h
      · rcases cov_union.mp h with h | h
        · exact not_cov_of_subset_box h₁ (Or.inr (by omega)) h
        · exact cv h

/-- **Visible vertices of a concatenation.**

Source: derived here. -/
theorem vis_union_iff (hac : a ≤ c) (hcb : c ≤ b) (h₁ : D₁ ⊆ box a c) (h₂ : D₂ ⊆ box c b)
    (v : ℕ) : Vis a b (D₁ ∪ D₂) v ↔ Vis a c D₁ v ∨ Vis c b D₂ v := by
  unfold Vis
  rw [free_union, cov_union]
  constructor
  · rintro ⟨hav, hvb, ⟨f1, f2⟩, hcov⟩
    by_cases hvc : v < c
    · exact Or.inl ⟨hav, hvc, f1, fun h => hcov (Or.inl h)⟩
    · exact Or.inr ⟨by omega, hvb, f2, fun h => hcov (Or.inr h)⟩
  · rintro (⟨hav, hvc, f1, c1⟩ | ⟨hcv, hvb, f2, c2⟩)
    · refine ⟨hav, by omega, ⟨f1, free_of_subset_box_of_lt h₂ (Or.inl hvc)⟩, ?_⟩
      rintro (h | h)
      · exact c1 h
      · exact not_cov_of_subset_box h₂ (Or.inl (by omega)) h
    · refine ⟨by omega, hvb, ⟨free_of_subset_box_of_lt h₁ (Or.inr hcv), f2⟩, ?_⟩
      rintro (h | h)
      · exact not_cov_of_subset_box h₁ (Or.inr (by omega)) h
      · exact c2 h

end Concat

section Wrap

variable {a b : ℕ} {D : Finset (ℕ × ℕ)}

theorem free_insert_iff {p : ℕ × ℕ} {v : ℕ} :
    Free (insert p D) v ↔ p.1 ≠ v ∧ p.2 ≠ v ∧ Free D v := by
  simp only [Free, Finset.mem_insert, forall_eq_or_imp]
  tauto

private theorem cov_insert_iff {p : ℕ × ℕ} {v : ℕ} :
    Cov (insert p D) v ↔ (p.1 < v ∧ v < p.2) ∨ Cov D v := by
  simp only [Cov, Finset.mem_insert, exists_eq_or_imp]

/-- **Internal saturation of a stack wrapped in an arc.** If `D` lives on $[a+1, b-1)$, then
`D` together with the arc $(a, b-1)$ is internally saturated on $[a, b)$ if and only if `D` is
internally saturated with no two visible vertices at distance at least `2`.

Source: derived here. -/
theorem base_insert_iff (hab : a + 3 ≤ b) (hD : D ⊆ box (a + 1) (b - 1)) :
    Base a b (insert (a, b - 1) D) ↔
      Base (a + 1) (b - 1) D ∧
        ∀ u v, Vis (a + 1) (b - 1) D u → Vis (a + 1) (b - 1) D v → u + 2 ≤ v → False := by
  have m : ∀ p ∈ D, a + 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b - 1 := fun p hp => mem_box.mp (hD hp)
  have hnot : (a, b - 1) ∉ D := fun h => by have := m _ h; simp at this
  constructor
  · rintro ⟨-, hnc, hs, hint⟩
    have hnc' : NoCross D := hnc.mono (Finset.subset_insert _ _)
    have hs' : Simple D := hs.mono (Finset.subset_insert _ _)
    have key : ∀ u v, a + 1 ≤ u → v < b - 1 → u + 2 ≤ v → Free D u → Free D v →
        ∃ p ∈ D, Crosses p u v := by
      intro u v hu hv huv fu fv
      have fu' : Free (insert (a, b - 1) D) u :=
        free_insert_iff.mpr ⟨by simp; omega, by simp; omega, fu⟩
      have fv' : Free (insert (a, b - 1) D) v :=
        free_insert_iff.mpr ⟨by simp; omega, by simp; omega, fv⟩
      rcases hint u v (by omega) (by omega) huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, -⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · simp only [Crosses] at hc
          omega
        · exact ⟨p, hp, hc⟩
      · exact absurd (cov_insert_iff.mpr (Or.inl ⟨by simp; omega, by simp; omega⟩)) cu
    refine ⟨⟨hD, hnc', hs', fun u v hu hv huv fu fv => Or.inl (key u v hu hv huv fu fv)⟩, ?_⟩
    rintro u v ⟨hu, -, fu, cu⟩ ⟨-, hv, fv, cv⟩ huv
    obtain ⟨p, hp, hc⟩ := key u v hu hv huv fu fv
    rcases hc with ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
    · exact cu ⟨p, hp, h1, h2⟩
    · exact cv ⟨p, hp, h1, h2⟩
  · rintro ⟨⟨-, hnc, hs, hint⟩, hvis⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact mem_box.mpr (by simp; omega)
      · have := m p hp
        exact mem_box.mpr (by omega)
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hq with rfl | hq
      · simp
      · have := m q hq
        simp only
        omega
      · have := m p hp
        simp only
        omega
      · exact hnc p hp q hq
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hq with rfl | hq
      · exact absurd rfl hpq
      · have := m q hq
        simp only
        omega
      · have := m p hp
        simp only
        omega
      · exact hs p hp q hq hpq
    · intro u v hu hv huv fu fv
      obtain ⟨hu1, hu2, fu'⟩ := free_insert_iff.mp fu
      obtain ⟨hv1, hv2, fv'⟩ := free_insert_iff.mp fv
      simp only at hu1 hu2 hv1 hv2
      rcases hint u v (by omega) (by omega) huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
      · exact Or.inl ⟨p, Finset.mem_insert_of_mem hp, hc⟩
      · exact absurd huv (fun h =>
          hvis u v ⟨by omega, by omega, fu', cu⟩ ⟨by omega, by omega, fv', cv⟩ h)

/-- **No vertex of $[a, b)$ is visible once the arc $(a, b-1)$ is added.**

Source: derived here. -/
theorem not_vis_insert (hab : a + 3 ≤ b) (v : ℕ) :
    ¬ Vis a b (insert (a, b - 1) D) v := by
  rintro ⟨hav, hvb, fv, cv⟩
  obtain ⟨h1, h2, -⟩ := free_insert_iff.mp fv
  simp only at h1 h2
  exact cv (cov_insert_iff.mpr (Or.inl ⟨by simp; omega, by simp; omega⟩))

end Wrap

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
