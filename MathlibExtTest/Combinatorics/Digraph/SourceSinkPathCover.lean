/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.SourceSinkPathCover
public import Mathlib.Tactic.FinCases

/-!
# Tests for source-to-sink path covers, transitive reductions and split graphs

Concrete checks of `Digraph.transReduction`, `Digraph.IsSTPathCover`,
`Digraph.minSTPathCoverSize` and `Digraph.splitGraph`, each unfolded directly, with positive
and negative examples. The digraphs are the strict order `fwd3` on `Fin 3` (arcs `0 → 1`,
`0 → 2`, `1 → 2`) and the diamond `diamond` on `Fin 4` (arcs `0 → 1`, `0 → 2`, `1 → 3`,
`2 → 3`).
-/

@[expose] public section

namespace SourceSinkPathCoverTest

open Digraph

/-- The strict order on `Fin 3` as a digraph: arcs `0 → 1`, `0 → 2` and `1 → 2`. -/
def fwd3 : Digraph (Fin 3) := ⟨fun a b => a < b⟩

/-- The diamond digraph on `Fin 4`: arcs `0 → 1`, `0 → 2`, `1 → 3` and `2 → 3`. -/
def diamond : Digraph (Fin 4) :=
  ⟨fun a b => (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)⟩

/-- Arcs of `fwd3` are decidable. -/
instance : DecidableRel fwd3.Adj := fun a b => inferInstanceAs (Decidable (a < b))

/-- Arcs of `diamond` are decidable. -/
instance : DecidableRel diamond.Adj := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)))

theorem fwd3_lt_of_transGen {a b : Fin 3} (h : Relation.TransGen fwd3.Adj a b) : a < b := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact ih.trans h

/-! ### `transReduction` -/

/-- The arc `0 → 1` survives the transitive reduction: no vertex lies strictly between. -/
example : fwd3.transReduction.Adj 0 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨c, h1, h2⟩
  have e1 := fwd3_lt_of_transGen h1
  have e2 := fwd3_lt_of_transGen h2
  have key : ∀ c : Fin 3, (0 : Fin 3) < c → c < 1 → False := by decide
  exact key c e1 e2

/-- The arc `0 → 2` is removed: the walk `0 → 1 → 2` passes through `1`. -/
example : ¬ fwd3.transReduction.Adj 0 2 := by
  rintro ⟨-, h⟩
  exact h ⟨1, Relation.TransGen.single (by decide), Relation.TransGen.single (by decide)⟩

/-- A non-arc stays a non-arc. -/
example : ¬ fwd3.transReduction.Adj 2 0 := fun h => absurd h.1 (by decide)

/-! ### `IsSTPathCover` -/

/-- The single path `[0, 1, 2]` covers `fwd3` from `0` to `2`. -/
theorem fwd3_cover : fwd3.IsSTPathCover 0 2 {[0, 1, 2]} := by
  refine ⟨fun p hp => ?_, fun v => ⟨[0, 1, 2], Finset.mem_singleton_self _, by
    fin_cases v <;> simp⟩⟩
  rw [Finset.mem_singleton] at hp
  subst hp
  refine ⟨⟨?_, rfl, rfl⟩, by decide⟩
  change List.IsChain (fun a b : Fin 3 => a < b) [0, 1, 2]
  decide

/-- The arc path `[0, 2]` misses vertex `1`, so it is no cover. -/
example : ¬ fwd3.IsSTPathCover 0 2 {[0, 2]} := by
  rintro ⟨-, hcov⟩
  obtain ⟨p, hp, h1⟩ := hcov 1
  rw [Finset.mem_singleton] at hp
  subst hp
  simp at h1

/-- `[0, 1]` covers no vertex `2` and does not end at `2`, so it is no cover. -/
example : ¬ fwd3.IsSTPathCover 0 2 {[0, 1]} := by
  rintro ⟨hp, -⟩
  have := (hp [0, 1] (Finset.mem_singleton_self _)).1.2.2
  simp at this

/-- `[0, 2, 1]` is no path: `2 → 1` is not an arc. -/
example : ¬ fwd3.IsSTPathCover 0 1 {[0, 2, 1]} := by
  rintro ⟨hp, -⟩
  have h := (hp [0, 2, 1] (Finset.mem_singleton_self _)).1.1
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
  exact absurd h.2.1 (by decide)

/-! ### `minSTPathCoverSize` -/

/-- One path covers `fwd3`, and the empty set covers nothing. -/
example : fwd3.minSTPathCoverSize 0 2 = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{[0, 1, 2]}, fwd3_cover, rfl⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rcases Nat.sInf_eq_zero.mp h0 with ⟨P, hP, hcard⟩ | hempty
    · rw [Finset.card_eq_zero] at hcard
      subst hcard
      obtain ⟨p, hp, -⟩ := hP.2 0
      simp at hp
    · exact (Set.eq_empty_iff_forall_notMem.mp hempty) 1 ⟨_, fwd3_cover, rfl⟩

theorem diamond_reach_one (y : Fin 4) (h : Relation.ReflTransGen diamond.Adj 1 y) :
    y = 1 ∨ y = 3 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hyz ih =>
    have step : ∀ x z : Fin 4, (x = 1 ∨ x = 3) → diamond.Adj x z → (z = 1 ∨ z = 3) := by
      decide
    exact step _ _ ih hyz

theorem diamond_reach_two (y : Fin 4) (h : Relation.ReflTransGen diamond.Adj 2 y) :
    y = 2 ∨ y = 3 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hyz ih =>
    have step : ∀ x z : Fin 4, (x = 2 ∨ x = 3) → diamond.Adj x z → (z = 2 ∨ z = 3) := by
      decide
    exact step _ _ ih hyz

theorem chain_head_reach {r : Fin 4 → Fin 4 → Prop} :
    ∀ {a : Fin 4} {l : List (Fin 4)}, (a :: l).IsChain r → ∀ z ∈ a :: l,
      Relation.ReflTransGen r a z
  | a, [], _, z, hz => by
    rw [List.mem_singleton] at hz
    rw [hz]
  | a, b :: l, h, z, hz => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hz with rfl | hz₁
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head h.1 (chain_head_reach h.2 z hz₁)

theorem chain_comparable {r : Fin 4 → Fin 4 → Prop} :
    ∀ {l : List (Fin 4)}, l.IsChain r → ∀ x ∈ l, ∀ y ∈ l,
      Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x
  | [], _, x, hx, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy => by
    rcases List.mem_cons.mp hx with rfl | hx₁
    · exact Or.inl (chain_head_reach h y hy)
    · rcases List.mem_cons.mp hy with rfl | hy₁
      · exact Or.inr (chain_head_reach h x hx)
      · exact chain_comparable h.tail x hx₁ y hy₁

/-- The diamond needs two paths from `0` to `3`: one path cannot pass through both `1` and
`2`. -/
example : diamond.minSTPathCoverSize 0 3 = 2 := by
  have hcov : diamond.IsSTPathCover 0 3 {[0, 1, 3], [0, 2, 3]} := by
    refine ⟨fun p hp => ?_, fun v => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · refine ⟨⟨?_, rfl, rfl⟩, by decide⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩
      · refine ⟨⟨?_, rfl, rfl⟩, by decide⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨Or.inl ⟨rfl, Or.inr rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩⟩
    · fin_cases v
      · exact ⟨[0, 1, 3], by simp, by simp⟩
      · exact ⟨[0, 1, 3], by simp, by simp⟩
      · exact ⟨[0, 2, 3], by simp, by simp⟩
      · exact ⟨[0, 1, 3], by simp, by simp⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, hcov, rfl⟩
  · rw [minSTPathCoverSize]
    apply le_csInf
    · exact ⟨_, ⟨_, hcov, rfl⟩⟩
    rintro k ⟨P, hP, rfl⟩
    by_contra hlt
    have hle : P.card ≤ 1 := by omega
    obtain ⟨p, hp, h1⟩ := hP.2 1
    obtain ⟨q, hq, h2⟩ := hP.2 2
    have hpq : p = q := Finset.card_le_one.mp hle p hp q hq
    subst hpq
    rcases chain_comparable (hP.1 p hp).1.1 1 h1 2 h2 with h | h
    · rcases diamond_reach_one 2 h with h' | h' <;> exact absurd h' (by decide)
    · rcases diamond_reach_two 1 h with h' | h' <;> exact absurd h' (by decide)

/-! ### `splitGraph` -/

/-- The arc `0 → 1` joins the left copy of `0` to the right copy of `1`. -/
example : fwd3.splitGraph.Adj (Sum.inl 0) (Sum.inr 1) := Or.inl ⟨0, 1, rfl, rfl, by decide⟩

/-- The same edge read from the right copy. -/
example : fwd3.splitGraph.Adj (Sum.inr 1) (Sum.inl 0) := Or.inr ⟨0, 1, rfl, rfl, by decide⟩

/-- No arc `1 → 0`, so the left copy of `1` and the right copy of `0` are not adjacent. -/
example : ¬ fwd3.splitGraph.Adj (Sum.inl 1) (Sum.inr 0) := by
  rintro (⟨a, b, ha, hb, h⟩ | ⟨a, b, ha, -, -⟩)
  · cases ha
    cases hb
    exact absurd h (by decide)
  · cases ha

/-- Two left copies are never adjacent, even for an arc `0 → 1`. -/
example : ¬ fwd3.splitGraph.Adj (Sum.inl 0) (Sum.inl 1) := by
  rintro (⟨a, b, -, hb, -⟩ | ⟨a, b, ha, -, -⟩)
  · cases hb
  · cases ha

/-- Two right copies are never adjacent. -/
example : ¬ fwd3.splitGraph.Adj (Sum.inr 0) (Sum.inr 1) := by
  rintro (⟨a, b, ha, -, -⟩ | ⟨a, b, -, hb, -⟩)
  · cases ha
  · cases hb

/-! ### Further checks -/

/-- The path `0 → 1 → 2 → 3` on `Fin 4` with the extra arc `0 → 3`. -/
def chain4 : Digraph (Fin 4) := ⟨fun a b => (b : ℕ) = a + 1 ∨ (a = 0 ∧ b = 3)⟩

/-- Arcs of `chain4` are decidable. -/
instance : DecidableRel chain4.Adj := fun a b =>
  inferInstanceAs (Decidable ((b : ℕ) = a + 1 ∨ (a = 0 ∧ b = 3)))

/-- The arc `0 → 3` is removed: the walk `0 → 1 → 2 → 3` joins its ends through `1`. -/
example : ¬ chain4.transReduction.Adj 0 3 := by
  rintro ⟨-, h⟩
  exact h ⟨1, Relation.TransGen.single (by decide),
    (Relation.TransGen.single (show chain4.Adj 1 2 by decide)).tail (by decide)⟩

/-- A walk that repeats vertices is no path, so `[0, 1, 0, 1]` is no cover even in the complete
digraph on `Fin 2`. -/
example : ¬ (⊤ : Digraph (Fin 2)).IsSTPathCover 0 1 {[0, 1, 0, 1]} := by
  rintro ⟨hp, -⟩
  exact absurd (hp _ (Finset.mem_singleton_self _)).2 (by decide)

end SourceSinkPathCoverTest
