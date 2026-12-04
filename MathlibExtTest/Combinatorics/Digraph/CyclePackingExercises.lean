/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.CyclePacking
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Week 13 exercises: length-constrained cycle packings

Checked companions to the Week 13 worked examples and exercises 13.2 and 13.3, stated about the
production API `MathlibExt.Combinatorics.CyclePacking` (`IsCyclePacking`, `IsPackable`,
`maxCovered`).

* `maxCovered_ne_one`: the optimum is never `1` (exercise 13.2).
* `isPackable_iff_bounded`: a decidable form of packability for a finite selection, with cycle
  lengths checked by bounded iterates; it is proved equivalent to `IsPackable` before any
  `decide` uses it on a concrete witness.
* Six-vertex graph `sixArcs` (arcs `01,10,12,23,31,34,43,42,25,54`): optimum `4` for cap `2`
  (unique selection `{0,1,3,4}`), optimum `5` for every cap `L ≥ 3` (so for caps `3` and `4`).
  Both `{0,1,2,4,5}` and `{0,1,2,3,4}` are cap-`3` optima, and the cap-`2` selection is contained
  in the latter: this example does *not* refute vertex-set containment. It does replace a trade:
  every cap-`2` optimal packing uses the 2-cycle `3 ↔ 4`, no five-vertex packing for any cap uses
  it, and for caps `3` and `4` no optimal packing uses the arc `4 → 3`.
* Exercise 13.1: `IsCycleOf` lists directed cycles; `six_cycle_two_iff`, `six_cycle_three_iff`,
  `six_no_cycle_four` and `six_cycle_five_iff` give every cycle of the six-vertex graph,
  `six_cycle_length` shows lengths are only `2, 3, 5`, and `six_packing_period(_ne_four)` transfers
  this to the production cycle lengths `minimalPeriod σ x` of any packing.
* Four-vertex graph `fourArcs` (`a,b,c,d = 0,1,2,3`, arcs `ab,ba,ac,cd,da`): unique cap-`2`
  optimum `{a,b}`, unique cap-`3` optimum `{a,c,d}`; hence `not_nestedOptimalSelections`.
-/

open Function MathlibExt.Combinatorics.CyclePacking

@[expose] public section

namespace MathlibExtTest.CyclePackingExercises

variable {V : Type*}

/-! ### General facts -/

/-- In a cap-`2` packing every selected vertex lies on a 2-cycle of arcs of `G`. -/
theorem IsCyclePacking.two_cycle {G : Digraph V} {S : Set V} {σ : Equiv.Perm S}
    (h : IsCyclePacking G 2 S σ) (x : S) :
    σ (σ x) = x ∧ G.Adj x (σ x) ∧ G.Adj (σ x) x := by
  have hp : minimalPeriod σ x = 2 := le_antisymm (h x).2.2 (h x).2.1
  have hit : σ (σ x) = x := by
    have := iterate_minimalPeriod (f := ⇑σ) (x := x)
    rw [hp] at this
    exact this
  refine ⟨hit, (h x).1, ?_⟩
  have := (h (σ x)).1
  rwa [hit] at this

/-- A packing permutation maps a selected vertex to a selected vertex. -/
theorem mem_of_apply {S : Set V} (σ : Equiv.Perm S) (x : S) {w : V} (e : (σ x : V) = w) :
    w ∈ S :=
  e ▸ (σ x).2

/-- Two distinct selected vertices cannot have the same successor. -/
theorem perm_collision {S : Set V} (σ : Equiv.Perm S) {a b w : V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hx : (σ ⟨a, ha⟩ : V) = w) (hy : (σ ⟨b, hb⟩ : V) = w) : False :=
  hab (congrArg Subtype.val (σ.injective (Subtype.ext (hx.trans hy.symm))))

/-- If the whole vertex set is not packable, the optimum is below `|V|`. -/
theorem maxCovered_lt_card_of_not_isPackable_univ [Fintype V] {G : Digraph V} {L : ℕ}
    (h : ¬ IsPackable G L Set.univ) : maxCovered G L < Fintype.card V := by
  obtain ⟨S, hS, hc⟩ := exists_isPackable_card_eq_maxCovered G L
  rw [← hc]
  refine lt_of_le_of_ne (Finset.card_le_univ S) fun h6 => h ?_
  rw [Finset.eq_univ_of_card S h6, Finset.coe_univ] at hS
  exact hS

/-- Cycle-length bounds via bounded iterates: `2 ≤ minimalPeriod f x ≤ L` iff `x` is moved and
returns to itself after some `k` steps with `1 ≤ k ≤ L`. -/
theorem period_bounds_iff {α : Type*} {f : α → α} {x : α} {L : ℕ} :
    (2 ≤ minimalPeriod f x ∧ minimalPeriod f x ≤ L) ↔
      f x ≠ x ∧ ∃ k ∈ Finset.Icc 1 L, f^[k] x = x := by
  constructor
  · rintro ⟨h2, hL⟩
    refine ⟨fun hfix => ?_, minimalPeriod f x, Finset.mem_Icc.mpr ⟨by omega, hL⟩,
      iterate_minimalPeriod⟩
    have := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · rintro ⟨hne, k, hk, hit⟩
    obtain ⟨hk1, hkL⟩ := Finset.mem_Icc.mp hk
    have hper : IsPeriodicPt f k x := hit
    have hpos := hper.minimalPeriod_pos (by omega)
    have hle := hper.minimalPeriod_le (by omega)
    have hne1 : minimalPeriod f x ≠ 1 := fun h1 => hne (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega

/-- Decidable form of packability for a finite selection: a global permutation fixing every
unselected vertex, following arcs, moving every selected vertex, and returning within `L`
steps. Proved equivalent to the production `IsPackable` through `isPackable_iff_exists_perm`. -/
theorem isPackable_iff_bounded (G : Digraph V) (L : ℕ) (S : Finset V) :
    IsPackable G L (S : Set V) ↔ ∃ τ : Equiv.Perm V, (∀ v, v ∉ S → τ v = v) ∧
      ∀ v ∈ S, G.Adj v (τ v) ∧ τ v ≠ v ∧ ∃ k ∈ Finset.Icc 1 L, τ^[k] v = v := by
  rw [isPackable_iff_exists_perm]
  constructor
  · rintro ⟨τ, hfix, hτ⟩
    exact ⟨τ, hfix, fun v hv => ⟨(hτ v hv).1, period_bounds_iff.mp (hτ v hv).2⟩⟩
  · rintro ⟨τ, hfix, hτ⟩
    exact ⟨τ, hfix, fun v hv => ⟨(hτ v hv).1, period_bounds_iff.mpr (hτ v hv).2⟩⟩

/-! ### The six-vertex worked example -/

/-- The ten arcs of the Week 13 six-vertex example. -/
def sixArcList : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 0), (1, 2), (2, 3), (3, 1), (3, 4), (4, 3), (4, 2), (2, 5), (5, 4)]

/-- The Week 13 six-vertex graph. -/
def sixArcs : Digraph (Fin 6) where
  Adj u v := (u, v) ∈ sixArcList

instance : DecidableRel sixArcs.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ sixArcList))

theorem six_out0 : ∀ w, sixArcs.Adj 0 w → w = 1 := by decide
theorem six_out1 : ∀ w, sixArcs.Adj 1 w → w = 0 ∨ w = 2 := by decide
theorem six_out2 : ∀ w, sixArcs.Adj 2 w → w = 3 ∨ w = 5 := by decide
theorem six_out3 : ∀ w, sixArcs.Adj 3 w → w = 1 ∨ w = 4 := by decide
theorem six_out5 : ∀ w, sixArcs.Adj 5 w → w = 4 := by decide
theorem six_not_adj_one_three : ¬ sixArcs.Adj 1 3 := by decide

/-- Only `0, 1, 3, 4` lie on 2-cycles. -/
theorem six_two_cycle_vertices :
    ∀ v w : Fin 6, sixArcs.Adj v w → sixArcs.Adj w v → v ∈ ({0, 1, 3, 4} : Finset (Fin 6)) := by
  decide

/-- Trades `0 ↔ 1` and `3 ↔ 4`. -/
def sixPerm2 : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 2, 4, 3, 5]
  invFun := ![1, 0, 2, 4, 3, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Trade `0 ↔ 1` and the triangle `2 → 5 → 4 → 2`. -/
def sixPerm3a : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 5, 3, 2, 4]
  invFun := ![1, 0, 4, 3, 5, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Trade `0 ↔ 1` and the triangle `2 → 3 → 4 → 2`. -/
def sixPerm3b : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 4, 2, 5]
  invFun := ![1, 0, 4, 2, 3, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem six_isPackable_two_0134 :
    IsPackable sixArcs 2 (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨sixPerm2, by decide, by decide⟩

theorem six_isPackable_three_01245 :
    IsPackable sixArcs 3 (({0, 1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨sixPerm3a, by decide, by decide⟩

theorem six_isPackable_three_01234 :
    IsPackable sixArcs 3 (({0, 1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨sixPerm3b, by decide, by decide⟩

/-- Every cap-`2` packable selection lies inside `{0, 1, 3, 4}`. -/
theorem six_subset_of_isPackable_two {S : Finset (Fin 6)}
    (h : IsPackable sixArcs 2 (S : Set (Fin 6))) : S ⊆ {0, 1, 3, 4} := by
  obtain ⟨σ, hσ⟩ := h
  intro v hv
  obtain ⟨-, h1, h2⟩ := IsCyclePacking.two_cycle hσ ⟨v, hv⟩
  exact six_two_cycle_vertices v _ h1 h2

/-- Cap `2`: optimum `4`. -/
theorem six_maxCovered_two : maxCovered sixArcs 2 = 4 := by
  rw [maxCovered_eq_iff]
  refine ⟨⟨{0, 1, 3, 4}, six_isPackable_two_0134, by decide⟩, fun S hS => ?_⟩
  exact (Finset.card_le_card (six_subset_of_isPackable_two hS)).trans (by decide)

/-- Cap `2`: the optimal selection is unique. -/
theorem six_cap2_optimum_unique {S : Finset (Fin 6)} (h : IsPackable sixArcs 2 (S : Set (Fin 6)))
    (hc : S.card = maxCovered sixArcs 2) : S = {0, 1, 3, 4} :=
  Finset.eq_of_subset_of_card_le (six_subset_of_isPackable_two h)
    (by rw [hc, six_maxCovered_two]; decide)

/-- No cap packs all six vertices: `0` and `5` take the only successors `1` and `4` of `3`. -/
theorem six_not_isPackable_univ (L : ℕ) : ¬ IsPackable sixArcs L (Set.univ : Set (Fin 6)) := by
  rintro ⟨σ, h⟩
  have a0 := six_out0 _ (h ⟨0, Set.mem_univ _⟩).1
  have a5 := six_out5 _ (h ⟨5, Set.mem_univ _⟩).1
  rcases six_out3 _ (h ⟨3, Set.mem_univ _⟩).1 with a3 | a3
  · exact perm_collision σ _ _ (by decide) a3 a0
  · exact perm_collision σ _ _ (by decide) a3 a5

/-- Every cap `L ≥ 3` (in particular caps `3` and `4`): optimum `5`. -/
theorem six_maxCovered_of_three_le {L : ℕ} (hL : 3 ≤ L) : maxCovered sixArcs L = 5 := by
  apply le_antisymm
  · have := maxCovered_lt_card_of_not_isPackable_univ (six_not_isPackable_univ L)
    rw [Fintype.card_fin] at this
    omega
  · have := card_le_maxCovered (six_isPackable_three_01245.mono hL)
    rwa [show ({0, 1, 2, 4, 5} : Finset (Fin 6)).card = 5 by decide] at this

theorem six_maxCovered_three : maxCovered sixArcs 3 = 5 := six_maxCovered_of_three_le le_rfl

theorem six_maxCovered_four : maxCovered sixArcs 4 = 5 := six_maxCovered_of_three_le (by decide)

/-- Both triangles give cap-`3` optima. -/
theorem six_cap3_optima :
    ({0, 1, 2, 4, 5} : Finset (Fin 6)).card = maxCovered sixArcs 3 ∧
      ({0, 1, 2, 3, 4} : Finset (Fin 6)).card = maxCovered sixArcs 3 := by
  rw [six_maxCovered_three]
  decide

/-- Vertex-set containment holds in the six-vertex example: every cap-`2` optimal selection is
contained in some optimal selection for every cap `L ≥ 3`. -/
theorem six_cap2_optimum_subset {L : ℕ} (hL : 3 ≤ L) {S : Finset (Fin 6)}
    (h : IsPackable sixArcs 2 (S : Set (Fin 6))) (hc : S.card = maxCovered sixArcs 2) :
    ∃ T : Finset (Fin 6), IsPackable sixArcs L (T : Set (Fin 6)) ∧
      T.card = maxCovered sixArcs L ∧ S ⊆ T := by
  refine ⟨{0, 1, 2, 3, 4}, six_isPackable_three_01234.mono hL, ?_, ?_⟩
  · rw [six_maxCovered_of_three_le hL]
    decide
  · rw [six_cap2_optimum_unique h hc]
    decide

/-- Every cap-`2` packing containing `3` and `4` uses the trade `3 ↔ 4`. -/
theorem six_cap2_uses_trade34 {S : Finset (Fin 6)} {σ : Equiv.Perm (S : Set (Fin 6))}
    (h : IsCyclePacking sixArcs 2 S σ) (h3 : (3 : Fin 6) ∈ (S : Set (Fin 6)))
    (h4 : (4 : Fin 6) ∈ (S : Set (Fin 6))) :
    σ ⟨3, h3⟩ = ⟨4, h4⟩ ∧ σ ⟨4, h4⟩ = ⟨3, h3⟩ := by
  obtain ⟨hit, -, hback⟩ := IsCyclePacking.two_cycle h ⟨3, h3⟩
  rcases six_out3 _ (h ⟨3, h3⟩).1 with a3 | a3
  · rw [a3] at hback
    exact absurd hback six_not_adj_one_three
  · have s3 : σ ⟨3, h3⟩ = ⟨4, h4⟩ := Subtype.ext a3
    refine ⟨s3, ?_⟩
    rw [← s3]
    exact hit

/-- No five-vertex packing, for any cap, keeps the trade `3 ↔ 4`. -/
theorem six_card_five_not_trade34 {L : ℕ} {S : Finset (Fin 6)} (hS : S.card = 5)
    {σ : Equiv.Perm (S : Set (Fin 6))} (h : IsCyclePacking sixArcs L S σ)
    (h3 : (3 : Fin 6) ∈ (S : Set (Fin 6))) (h4 : (4 : Fin 6) ∈ (S : Set (Fin 6))) :
    ¬ (σ ⟨3, h3⟩ = ⟨4, h4⟩ ∧ σ ⟨4, h4⟩ = ⟨3, h3⟩) := by
  rintro ⟨e3, e4⟩
  have v3 : (σ ⟨3, h3⟩ : Fin 6) = 4 := congrArg Subtype.val e3
  have v4 : (σ ⟨4, h4⟩ : Fin 6) = 3 := congrArg Subtype.val e4
  by_cases h5 : (5 : Fin 6) ∈ (S : Set (Fin 6))
  · exact perm_collision σ h5 h3 (by decide) (six_out5 _ (h ⟨5, h5⟩).1) v3
  · have h2 : (2 : Fin 6) ∈ (S : Set (Fin 6)) := by
      by_contra h2
      have hsub : S ⊆ {0, 1, 3, 4} := by
        intro x hx
        have key : ∀ y : Fin 6, y ≠ 2 → y ≠ 5 → y ∈ ({0, 1, 3, 4} : Finset (Fin 6)) := by
          decide
        exact key x (by rintro rfl; exact h2 hx) (by rintro rfl; exact h5 hx)
      have := Finset.card_le_card hsub
      rw [hS] at this
      exact absurd this (by decide)
    rcases six_out2 _ (h ⟨2, h2⟩).1 with a2 | a2
    · exact perm_collision σ h2 h4 (by decide) a2 v4
    · exact h5 (mem_of_apply σ _ a2)

/-- Trades are replaced: every cap-`3` or cap-`4` optimal packing drops the trade `3 ↔ 4` that
every cap-`2` optimal packing uses. -/
theorem six_optimal_not_trade34 {L : ℕ} (hL : 3 ≤ L) {S : Finset (Fin 6)}
    (hc : S.card = maxCovered sixArcs L) {σ : Equiv.Perm (S : Set (Fin 6))}
    (h : IsCyclePacking sixArcs L S σ) (h3 : (3 : Fin 6) ∈ (S : Set (Fin 6)))
    (h4 : (4 : Fin 6) ∈ (S : Set (Fin 6))) :
    ¬ (σ ⟨3, h3⟩ = ⟨4, h4⟩ ∧ σ ⟨4, h4⟩ = ⟨3, h3⟩) :=
  six_card_five_not_trade34 (hc.trans (six_maxCovered_of_three_le hL)) h h3 h4

/-- Arcs are replaced too: for caps `3 ≤ L ≤ 4` no optimal packing uses the arc `4 → 3`
(the only alternative is the 5-cycle `1 → 2 → 5 → 4 → 3 → 1`). -/
theorem six_optimal_not_arc43 {L : ℕ} (hL3 : 3 ≤ L) (hL : L ≤ 4) {S : Finset (Fin 6)}
    (hc : S.card = maxCovered sixArcs L) {σ : Equiv.Perm (S : Set (Fin 6))}
    (h : IsCyclePacking sixArcs L S σ) (h4 : (4 : Fin 6) ∈ (S : Set (Fin 6))) :
    (σ ⟨4, h4⟩ : Fin 6) ≠ 3 := by
  have hS : S.card = 5 := hc.trans (six_maxCovered_of_three_le hL3)
  intro e4
  have h3 := mem_of_apply σ _ e4
  rcases six_out3 _ (h ⟨3, h3⟩).1 with a3 | a3
  · have h1 := mem_of_apply σ _ a3
    have h0 : (0 : Fin 6) ∉ (S : Set (Fin 6)) := fun h0 =>
      perm_collision σ h0 h3 (by decide) (six_out0 _ (h ⟨0, h0⟩).1) a3
    rcases six_out1 _ (h ⟨1, h1⟩).1 with a1 | a1
    · exact h0 (mem_of_apply σ _ a1)
    have h2 := mem_of_apply σ _ a1
    rcases six_out2 _ (h ⟨2, h2⟩).1 with a2 | a2
    · exact perm_collision σ h2 h4 (by decide) a2 e4
    have h5 := mem_of_apply σ _ a2
    have s1 : σ ⟨1, h1⟩ = ⟨2, h2⟩ := Subtype.ext a1
    have s2 : σ ⟨2, h2⟩ = ⟨5, h5⟩ := Subtype.ext a2
    have s5 : σ ⟨5, h5⟩ = ⟨4, h4⟩ := Subtype.ext (six_out5 _ (h ⟨5, h5⟩).1)
    have s4 : σ ⟨4, h4⟩ = ⟨3, h3⟩ := Subtype.ext e4
    obtain ⟨hlo, hhi⟩ := (h ⟨1, h1⟩).2
    have hit := iterate_minimalPeriod (f := ⇑σ) (x := ⟨1, h1⟩)
    generalize minimalPeriod (⇑σ) ⟨1, h1⟩ = m at hlo hhi hit
    have hm4 : m ≤ 4 := hhi.trans hL
    interval_cases m
    · change σ (σ ⟨1, h1⟩) = ⟨1, h1⟩ at hit
      rw [s1, s2] at hit
      have e := congrArg Subtype.val hit
      change (5 : Fin 6) = 1 at e
      exact absurd e (by decide)
    · change σ (σ (σ ⟨1, h1⟩)) = ⟨1, h1⟩ at hit
      rw [s1, s2, s5] at hit
      have e := congrArg Subtype.val hit
      change (4 : Fin 6) = 1 at e
      exact absurd e (by decide)
    · change σ (σ (σ (σ ⟨1, h1⟩))) = ⟨1, h1⟩ at hit
      rw [s1, s2, s5, s4] at hit
      have e := congrArg Subtype.val hit
      change (3 : Fin 6) = 1 at e
      exact absurd e (by decide)
  · exact six_card_five_not_trade34 hS h h3 h4 ⟨Subtype.ext a3, Subtype.ext e4⟩

/-! ### Exercise 13.1: every directed cycle of the six-vertex graph -/

/-- `c` lists a directed cycle of length `k` in `G`: each entry has an arc to the next one,
cyclically (`i + 1` wraps around in `Fin k`), and the entries are distinct. -/
def IsCycleOf (G : Digraph V) {k : ℕ} [NeZero k] (c : Fin k → V) : Prop :=
  (∀ i, G.Adj (c i) (c (i + 1))) ∧ Function.Injective c

instance {G : Digraph V} [DecidableRel G.Adj] [DecidableEq V] {k : ℕ} [NeZero k]
    (c : Fin k → V) : Decidable (IsCycleOf G c) :=
  inferInstanceAs (Decidable ((∀ i, G.Adj (c i) (c (i + 1))) ∧ Function.Injective c))

/-- The cycle of a packing permutation through `x`, read off by iterating, is a directed
cycle of `G` whose length is the production cycle length `minimalPeriod σ x`. -/
theorem IsCyclePacking.isCycleOf_orbit {G : Digraph V} {L : ℕ} {S : Set V} {σ : Equiv.Perm S}
    (h : IsCyclePacking G L S σ) (x : S) {k : ℕ} [NeZero k] (hk : minimalPeriod σ x = k) :
    IsCycleOf G (fun i : Fin k => ((σ^[i.val] x : S) : V)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have e : σ^[(i + 1 : Fin k).val] x = σ (σ^[i.val] x) := by
      have hm := iterate_mod_minimalPeriod_eq (f := ⇑σ) (x := x) (n := i.val + 1)
      rw [hk] at hm
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hm, iterate_succ_apply']
    show G.Adj ((σ^[i.val] x : S) : V) ((σ^[(i + 1 : Fin k).val] x : S) : V)
    rw [e]
    exact (h _).1
  · have hi : i.val < minimalPeriod σ x := hk ▸ i.isLt
    have hj : j.val < minimalPeriod σ x := hk ▸ j.isLt
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp (Subtype.ext hij))

/-- No cycle of length `1`: the graph has no self-loops. -/
theorem six_no_cycle_one : ∀ a : Fin 6, ¬ IsCycleOf sixArcs ![a] := by decide

/-- **Exercise 13.1, length 2:** exactly `0 ↔ 1` and `3 ↔ 4` (listed with both starting points). -/
theorem six_cycle_two_iff : ∀ a b : Fin 6,
    IsCycleOf sixArcs ![a, b] ↔ (a, b) ∈ [(0, 1), (1, 0), (3, 4), (4, 3)] := by
  decide

/-- **Exercise 13.1, length 3:** exactly `1 → 2 → 3 → 1`, `2 → 3 → 4 → 2` and `2 → 5 → 4 → 2`
(each listed with all three starting points). -/
theorem six_cycle_three_iff : ∀ a b c : Fin 6,
    IsCycleOf sixArcs ![a, b, c] ↔ (a, b, c) ∈
      [(1, 2, 3), (2, 3, 1), (3, 1, 2), (2, 3, 4), (3, 4, 2), (4, 2, 3),
        (2, 5, 4), (5, 4, 2), (4, 2, 5)] := by
  decide

theorem six_no_cycle_four_aux : ∀ a b c d : Fin 6, ¬ IsCycleOf sixArcs ![a, b, c, d] := by
  decide

/-- **Exercise 13.1, length 4:** none. -/
theorem six_no_cycle_four (c : Fin 4 → Fin 6) : ¬ IsCycleOf sixArcs c := by
  have e : c = ![c 0, c 1, c 2, c 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact six_no_cycle_four_aux _ _ _ _

theorem six_cycle_five_aux : ∀ a b c d e : Fin 6,
    sixArcs.Adj a b → sixArcs.Adj b c → sixArcs.Adj c d → sixArcs.Adj d e → sixArcs.Adj e a →
      Function.Injective ![a, b, c, d, e] → (a, b, c, d, e) ∈
        [(1, 2, 5, 4, 3), (2, 5, 4, 3, 1), (5, 4, 3, 1, 2), (4, 3, 1, 2, 5), (3, 1, 2, 5, 4)] := by
  decide

/-- The one longer cycle: `1 → 2 → 5 → 4 → 3 → 1` (listed with all five starting points). -/
theorem six_cycle_five_iff (a b c d e : Fin 6) :
    IsCycleOf sixArcs ![a, b, c, d, e] ↔ (a, b, c, d, e) ∈
      [(1, 2, 5, 4, 3), (2, 5, 4, 3, 1), (5, 4, 3, 1, 2), (4, 3, 1, 2, 5), (3, 1, 2, 5, 4)] := by
  constructor
  · rintro ⟨hadj, hinj⟩
    exact six_cycle_five_aux _ _ _ _ _ (hadj 0) (hadj 1) (hadj 2) (hadj 3) (hadj 4) hinj
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide

theorem six_no_cycle_six_aux : ∀ a b c d e f : Fin 6,
    sixArcs.Adj a b → sixArcs.Adj b c → sixArcs.Adj c d → sixArcs.Adj d e → sixArcs.Adj e f →
      sixArcs.Adj f a → ![a, b, c, d, e, f] 0 = ![a, b, c, d, e, f] 1 ∨ ¬ Function.Injective
        ![a, b, c, d, e, f] := by
  decide

/-- No cycle of length `6` (a Hamiltonian cycle). -/
theorem six_no_cycle_six (c : Fin 6 → Fin 6) : ¬ IsCycleOf sixArcs c := by
  rintro ⟨hadj, hinj⟩
  have e : c = ![c 0, c 1, c 2, c 3, c 4, c 5] := by funext i; fin_cases i <;> rfl
  rw [e] at hinj
  rcases six_no_cycle_six_aux _ _ _ _ _ _ (hadj 0) (hadj 1) (hadj 2) (hadj 3) (hadj 4) (hadj 5)
    with h01 | hn
  · exact absurd (hinj h01) (by decide)
  · exact hn hinj

/-- Every directed cycle of the six-vertex graph has length `2`, `3` or `5`. -/
theorem six_cycle_length {k : ℕ} [NeZero k] (c : Fin k → Fin 6) (hc : IsCycleOf sixArcs c) :
    k = 2 ∨ k = 3 ∨ k = 5 := by
  have hk6 : k ≤ 6 := by simpa using Fintype.card_le_of_injective c hc.2
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  interval_cases k
  · have e : c = ![c 0] := by funext i; fin_cases i; rfl
    rw [e] at hc
    exact absurd hc (six_no_cycle_one _)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hc (six_no_cycle_four c)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hc (six_no_cycle_six c)

/-- In the production API: every cycle of every packing of the six-vertex graph (any selection,
any cap) has length `2`, `3` or `5`; in particular never `4`. -/
theorem six_packing_period {L : ℕ} {S : Set (Fin 6)} {σ : Equiv.Perm S}
    (h : IsCyclePacking sixArcs L S σ) (x : S) :
    minimalPeriod σ x = 2 ∨ minimalPeriod σ x = 3 ∨ minimalPeriod σ x = 5 := by
  have h2 := (h x).2.1
  have : NeZero (minimalPeriod σ x) := ⟨by omega⟩
  exact six_cycle_length _ (IsCyclePacking.isCycleOf_orbit h x rfl)

theorem six_packing_period_ne_four {L : ℕ} {S : Set (Fin 6)} {σ : Equiv.Perm S}
    (h : IsCyclePacking sixArcs L S σ) (x : S) : minimalPeriod σ x ≠ 4 := by
  rcases six_packing_period h x with e | e | e <;> rw [e] <;> decide

/-- The 5-cycle `1 → 2 → 5 → 4 → 3 → 1`. -/
def sixPerm5 : Equiv.Perm (Fin 6) where
  toFun := ![0, 2, 5, 1, 3, 4]
  invFun := ![0, 3, 1, 4, 5, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- With `L ≥ 5` the 5-cycle covers five vertices, no better than the cap-`3` optimum
(`six_maxCovered_of_three_le`). -/
theorem six_isPackable_five_12345 :
    IsPackable sixArcs 5 (({1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨sixPerm5, by decide, by decide⟩

/-! ### The four-vertex counterexample to vertex-set containment -/

/-- Arcs `a → b`, `b → a`, `a → c`, `c → d`, `d → a` with `a, b, c, d = 0, 1, 2, 3`. -/
def fourArcList : List (Fin 4 × Fin 4) := [(0, 1), (1, 0), (0, 2), (2, 3), (3, 0)]

/-- The four-vertex graph of Solution 13.3. -/
def fourArcs : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ fourArcList

instance : DecidableRel fourArcs.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ fourArcList))

theorem four_out1 : ∀ w, fourArcs.Adj 1 w → w = 0 := by decide
theorem four_out2 : ∀ w, fourArcs.Adj 2 w → w = 3 := by decide
theorem four_out3 : ∀ w, fourArcs.Adj 3 w → w = 0 := by decide

theorem four_two_cycle_vertices :
    ∀ v w : Fin 4, fourArcs.Adj v w → fourArcs.Adj w v → v ∈ ({0, 1} : Finset (Fin 4)) := by
  decide

/-- The trade `a ↔ b`. -/
def fourPerm2 : Equiv.Perm (Fin 4) where
  toFun := ![1, 0, 2, 3]
  invFun := ![1, 0, 2, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The triangle `a → c → d → a`. -/
def fourPerm3 : Equiv.Perm (Fin 4) where
  toFun := ![2, 1, 3, 0]
  invFun := ![3, 1, 0, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem four_isPackable_two_01 :
    IsPackable fourArcs 2 (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨fourPerm2, by decide, by decide⟩

theorem four_isPackable_three_023 :
    IsPackable fourArcs 3 (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
  (isPackable_iff_bounded _ _ _).mpr ⟨fourPerm3, by decide, by decide⟩

theorem four_subset_of_isPackable_two {S : Finset (Fin 4)}
    (h : IsPackable fourArcs 2 (S : Set (Fin 4))) : S ⊆ {0, 1} := by
  obtain ⟨σ, hσ⟩ := h
  intro v hv
  obtain ⟨-, h1, h2⟩ := IsCyclePacking.two_cycle hσ ⟨v, hv⟩
  exact four_two_cycle_vertices v _ h1 h2

theorem four_maxCovered_two : maxCovered fourArcs 2 = 2 := by
  rw [maxCovered_eq_iff]
  refine ⟨⟨{0, 1}, four_isPackable_two_01, by decide⟩, fun S hS => ?_⟩
  exact (Finset.card_le_card (four_subset_of_isPackable_two hS)).trans (by decide)

/-- The unique cap-`2` optimum is `{a, b}`. -/
theorem four_cap2_optimum_unique {S : Finset (Fin 4)} (h : IsPackable fourArcs 2 (S : Set (Fin 4)))
    (hc : S.card = maxCovered fourArcs 2) : S = {0, 1} :=
  Finset.eq_of_subset_of_card_le (four_subset_of_isPackable_two h)
    (by rw [hc, four_maxCovered_two]; decide)

/-- No cap packs all four vertices: `b` and `d` both point only to `a`. -/
theorem four_not_isPackable_univ (L : ℕ) : ¬ IsPackable fourArcs L (Set.univ : Set (Fin 4)) := by
  rintro ⟨σ, h⟩
  exact perm_collision σ (Set.mem_univ 1) (Set.mem_univ 3) (by decide)
    (four_out1 _ (h ⟨1, Set.mem_univ _⟩).1) (four_out3 _ (h ⟨3, Set.mem_univ _⟩).1)

/-- For any cap, the only packable three-vertex selection is `{a, c, d}`. -/
theorem four_eq_of_isPackable_card_three {L : ℕ} {S : Finset (Fin 4)}
    (h : IsPackable fourArcs L (S : Set (Fin 4))) (hc : S.card = 3) : S = {0, 2, 3} := by
  obtain ⟨σ, h⟩ := h
  have h1 : (1 : Fin 4) ∉ (S : Set (Fin 4)) := by
    intro h1
    have a1 := four_out1 _ (h ⟨1, h1⟩).1
    have h3 : (3 : Fin 4) ∉ (S : Set (Fin 4)) := fun h3 =>
      perm_collision σ h1 h3 (by decide) a1 (four_out3 _ (h ⟨3, h3⟩).1)
    have h2 : (2 : Fin 4) ∉ (S : Set (Fin 4)) := fun h2 =>
      h3 (mem_of_apply σ _ (four_out2 _ (h ⟨2, h2⟩).1))
    have hsub : S ⊆ {0, 1} := by
      intro x hx
      have key : ∀ y : Fin 4, y ≠ 2 → y ≠ 3 → y ∈ ({0, 1} : Finset (Fin 4)) := by decide
      exact key x (by rintro rfl; exact h2 hx) (by rintro rfl; exact h3 hx)
    have := Finset.card_le_card hsub
    rw [hc] at this
    exact absurd this (by decide)
  have hsub : S ⊆ {0, 2, 3} := by
    intro x hx
    have key : ∀ y : Fin 4, y ≠ 1 → y ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
    exact key x (by rintro rfl; exact h1 hx)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)

theorem four_maxCovered_of_three_le {L : ℕ} (hL : 3 ≤ L) : maxCovered fourArcs L = 3 := by
  apply le_antisymm
  · have := maxCovered_lt_card_of_not_isPackable_univ (four_not_isPackable_univ L)
    rw [Fintype.card_fin] at this
    omega
  · have := card_le_maxCovered (four_isPackable_three_023.mono hL)
    rwa [show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide] at this

theorem four_maxCovered_three : maxCovered fourArcs 3 = 3 := four_maxCovered_of_three_le le_rfl

/-- The unique cap-`3` optimum is `{a, c, d}`. -/
theorem four_cap3_optimum_unique {S : Finset (Fin 4)} (h : IsPackable fourArcs 3 (S : Set (Fin 4)))
    (hc : S.card = maxCovered fourArcs 3) : S = {0, 2, 3} :=
  four_eq_of_isPackable_card_three h (hc.trans four_maxCovered_three)

/-- The claim of Exercise 13.3, for vertex sets: every maximum selection for cap `2` is
contained in some maximum selection for cap `3`. -/
def NestedOptimalSelections : Prop :=
  ∀ (W : Type) [Fintype W] (G : Digraph W) (S : Finset W), IsPackable G 2 (S : Set W) →
    S.card = maxCovered G 2 →
      ∃ T : Finset W, IsPackable G 3 (T : Set W) ∧ T.card = maxCovered G 3 ∧ S ⊆ T

/-- **Exercise 13.3.** The nesting claim is false, even for vertex sets: in `fourArcs` the
unique cap-`2` optimum `{a, b}` is not inside the unique cap-`3` optimum `{a, c, d}`. -/
theorem not_nestedOptimalSelections : ¬ NestedOptimalSelections := by
  intro hN
  obtain ⟨T, hT, hc, hsub⟩ :=
    hN (Fin 4) fourArcs {0, 1} four_isPackable_two_01 (by rw [four_maxCovered_two]; decide)
  rw [four_cap3_optimum_unique hT hc] at hsub
  exact absurd hsub (by decide)

end MathlibExtTest.CyclePackingExercises

/-! Axiom audit (no `sorryAx`, no native reduction, no custom axioms expected). -/
#print axioms MathlibExt.Combinatorics.CyclePacking.maxCovered_ne_one
#print axioms MathlibExtTest.CyclePackingExercises.isPackable_iff_bounded
#print axioms MathlibExtTest.CyclePackingExercises.six_maxCovered_two
#print axioms MathlibExtTest.CyclePackingExercises.six_cap2_optimum_unique
#print axioms MathlibExtTest.CyclePackingExercises.six_maxCovered_three
#print axioms MathlibExtTest.CyclePackingExercises.six_maxCovered_four
#print axioms MathlibExtTest.CyclePackingExercises.six_maxCovered_of_three_le
#print axioms MathlibExtTest.CyclePackingExercises.six_cap3_optima
#print axioms MathlibExtTest.CyclePackingExercises.six_cap2_optimum_subset
#print axioms MathlibExtTest.CyclePackingExercises.six_cap2_uses_trade34
#print axioms MathlibExtTest.CyclePackingExercises.six_optimal_not_trade34
#print axioms MathlibExtTest.CyclePackingExercises.six_optimal_not_arc43
#print axioms MathlibExtTest.CyclePackingExercises.IsCyclePacking.isCycleOf_orbit
#print axioms MathlibExtTest.CyclePackingExercises.six_cycle_two_iff
#print axioms MathlibExtTest.CyclePackingExercises.six_cycle_three_iff
#print axioms MathlibExtTest.CyclePackingExercises.six_no_cycle_four
#print axioms MathlibExtTest.CyclePackingExercises.six_cycle_five_iff
#print axioms MathlibExtTest.CyclePackingExercises.six_no_cycle_six
#print axioms MathlibExtTest.CyclePackingExercises.six_cycle_length
#print axioms MathlibExtTest.CyclePackingExercises.six_packing_period
#print axioms MathlibExtTest.CyclePackingExercises.six_packing_period_ne_four
#print axioms MathlibExtTest.CyclePackingExercises.six_isPackable_five_12345
#print axioms MathlibExtTest.CyclePackingExercises.four_cap2_optimum_unique
#print axioms MathlibExtTest.CyclePackingExercises.four_cap3_optimum_unique
#print axioms MathlibExtTest.CyclePackingExercises.not_nestedOptimalSelections
