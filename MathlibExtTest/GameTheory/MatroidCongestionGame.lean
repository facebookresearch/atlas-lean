/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatroidCongestionGame
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.NormNum

/-! Tests for best-response dynamics in matroid congestion games.

The rank-one uniform matroid on `Fin (m + 1)`, whose bases are the singletons, makes every
singleton congestion game, in which each player picks one resource, a matroid congestion game;
`bestResponse_convergence` with `rk = 1` then bounds its best-response sequences by `n² (m + 1)`
moves. On two links whose delay is the load, with two players: from both players on link `0`,
player `0`'s move to link `1` is a best-response move, hence an improving move, the result is a
pure Nash equilibrium, and every best-response sequence has at most `n² rk = 4` moves. -/

@[expose] public section

open MathlibExt.GameTheory.PotentialGame

namespace MathlibExtTest.GameTheory.MatroidCongestionGame

/- The rank-one uniform matroid on `Fin (m + 1)`: its bases are the singletons. -/
private noncomputable def singletons (m : ℕ) : Matroid (Fin (m + 1)) :=
  Matroid.ofIsBaseOfFinite Set.finite_univ (fun X => ∃ x, X = {x}) ⟨{0}, 0, rfl⟩
    (by
      rintro X Y ⟨x, rfl⟩ ⟨y, rfl⟩ a ⟨ha, hay⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      have hay' : a ≠ y := fun h => hay (h ▸ rfl)
      exact ⟨y, ⟨rfl, fun h => hay' (Set.mem_singleton_iff.1 h).symm⟩, y, by simp⟩)
    (fun _ _ => Set.subset_univ _)

private theorem singletons_isBase {m : ℕ} (B : Finset (Fin (m + 1))) :
    (singletons m).IsBase (B : Set (Fin (m + 1))) ↔ ∃ x, B = {x} := by
  change (∃ x, (B : Set (Fin (m + 1))) = {x}) ↔ ∃ x, B = {x}
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.coe_eq_singleton.1 hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

private theorem singletons_eRank (m : ℕ) : (singletons m).eRank ≤ (1 : ℕ) := by
  have h := ((singletons_isBase (m := m) {0}).2 ⟨0, rfl⟩).encard_eq_eRank
  rw [← h]
  simp

/-- Singleton congestion games are matroid congestion games of rank one, so their
best-response sequences have at most `n² (m + 1)` moves on `m + 1` resources. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : CongestionGame ι (Fin (m + 1)) (fun _ => Fin (m + 1)))
    (huses : ∀ i a, G.uses i a = {a}) (L : ℕ) (s : ℕ → ∀ _ : ι, Fin (m + 1))
    (hs : ∀ j < L, BestResponseMove G.cost (s (j + 1)) (s j)) :
    L ≤ Fintype.card ι ^ 2 * (m + 1) := by
  have hM : G.IsMatroidGame fun _ => singletons m := by
    intro i B
    rw [singletons_isBase]
    simp only [huses]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
  have := (hM.bestResponse_convergence fun _ => singletons_eRank m).1 L s hs
  simpa using this

/- Two players each pick one of two links, and a link used by `k` players has delay `k`. -/
private noncomputable def twoLinks : CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) where
  uses _ a := {a}
  delay _ k := k

private theorem twoLinks_isMatroidGame : twoLinks.IsMatroidGame fun _ => singletons 1 := by
  intro i B
  rw [singletons_isBase]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/- Both players on link `0`, and player `0` moved to link `1`. -/
private def start : Fin 2 → Fin 2 := fun _ => 0

private def moved : Fin 2 → Fin 2 := Function.update start 0 1

/- A player's cost is the load of its link. -/
private theorem twoLinks_cost (i : Fin 2) (s : Fin 2 → Fin 2) :
    twoLinks.cost i s = (twoLinks.load s (s i) : ℝ) := by
  change ∑ e ∈ ({s i} : Finset (Fin 2)), ((twoLinks.load s e : ℕ) : ℝ) = _
  rw [Finset.sum_singleton]

/- Player `0`'s move from link `0` to link `1` is a best-response move. -/
private theorem bestResponseMove_start : BestResponseMove twoLinks.cost moved start := by
  have h : twoLinks.load moved (moved 0) < twoLinks.load start (start 0) ∧
      ∀ b : Fin 2, twoLinks.load moved (moved 0) ≤
        twoLinks.load (Function.update start 0 b) (Function.update start 0 b 0) := by
    decide
  refine ⟨0, 1, rfl, ?_, fun b => ?_⟩
  · rw [twoLinks_cost, twoLinks_cost]
    exact_mod_cast h.1
  · rw [twoLinks_cost, twoLinks_cost]
    exact_mod_cast h.2 b

-- It is in particular a strictly improving move.
example : ImprovingMove twoLinks.cost moved start := bestResponseMove_start.improvingMove

/-- The players on different links form a pure Nash equilibrium: moving to the other link
doubles a player's delay. -/
example : IsPureNash twoLinks.cost moved := by
  intro i b
  have h : ∀ i b : Fin 2, twoLinks.load moved (moved i) ≤
      twoLinks.load (Function.update moved i b) (Function.update moved i b i) := by
    decide
  rw [twoLinks_cost, twoLinks_cost]
  exact_mod_cast h i b

/-- With two players, two links and identical delays, every best-response sequence has at
most `n² rk = 4` moves. -/
example (L : ℕ) (s : ℕ → Fin 2 → Fin 2)
    (hs : ∀ j < L, BestResponseMove twoLinks.cost (s (j + 1)) (s j)) : L ≤ 4 := by
  have := (twoLinks_isMatroidGame.bestResponse_convergence fun _ => singletons_eRank 1).2.1
    (fun _ _ => rfl) L s hs
  simpa using this

end MathlibExtTest.GameTheory.MatroidCongestionGame
