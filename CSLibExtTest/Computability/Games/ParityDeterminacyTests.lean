/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.ParityDeterminacy
import Mathlib.Tactic.FinCases

/-!
# Tests for positional determinacy of finite parity games

A three-position game on `Fin 3`: position `0` belongs to `even`, has priority `1` and moves to
`1` or `2`; position `1` belongs to `odd`, has priority `2` and moves to `0` or `1`; position `2`
belongs to `odd`, has priority `3` and moves to `1` or `2`.

* `even` wins from `0` and from `1` with the positional strategy that moves from `0` to `1`: every
  play from `0` or `1` conforming to it stays in `{0, 1}` and visits `1`, of priority `2`,
  infinitely often.
* `odd` wins from `2` by staying at `2`, and `even` has no winning strategy from `2`, so the
  winning regions are exactly `{0, 1}` for `even` and `{2}` for `odd`.
* Positional determinacy turns "`even` has no winning strategy from `2`" into a winning positional
  strategy of `odd` from `2`.
* In any pair of strategies such as `exists_forall_winsFrom_or_winsFrom` provides, the strategy of
  `even` wins from `0` and `1`, and the strategy of `odd` wins from `2`.
* A strategy of `even` that wins from `0` moves from `0` to `1`; so does the strategy of `even`
  that `uniform_positional_determinacy` provides, and every play from `0` that conforms to it
  stays in the winning region `{0, 1}`.
* The theorem applies to games whose positions form a type in `Type`.
-/

@[expose] public section

namespace Cslib.Games.ParityGame.DeterminacyTests

open Cslib.ωSequence Filter

/-- `0` (owned by `even`, priority `1`) moves to `1` or `2`; `1` (owned by `odd`, priority `2`)
moves to `0` or `1`; `2` (owned by `odd`, priority `3`) moves to `1` or `2`. -/
def game : ParityGame (Fin 3) where
  owner v := if v = 0 then .even else .odd
  Move v w := (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (v = 1 ∧ (w = 0 ∨ w = 1)) ∨ (v = 2 ∧ (w = 1 ∨ w = 2))
  priority v := v.val + 1
  serial v := by fin_cases v <;> decide

/-- The strategy of `even` that moves from `0` to `1`. -/
def toOne : game.PositionalStrategy .even where
  next _ := 1
  legal v hv := by fin_cases v <;> simp_all [game]

/-- The strategy of `odd` that stays at `1` and at `2`. -/
def stay : game.PositionalStrategy .odd where
  next v := if v = 0 then 1 else v
  legal v hv := by fin_cases v <;> simp_all [game]

/-- A play from `0` or `1` conforming to `toOne` never visits `2`. -/
theorem ne_two_of_conforms_toOne {π : ωSequence (Fin 3)} (hπ : game.IsPlay π)
    (hconf : Conforms toOne π) (h0 : π 0 ≠ 2) (i : ℕ) : π i ≠ 2 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    by_cases h : π i = 0
    · rw [hconf i (by simp [game, h])]
      exact (by decide : (1 : Fin 3) ≠ 2)
    · have hmove := hπ i
      have h1 : π i = 1 := by omega
      rw [h1] at hmove
      simp only [game] at hmove
      omega

/-- `even` wins from `0` and from `1` with `toOne`. -/
theorem winsFrom_toOne {v : Fin 3} (hv : v ≠ 2) : WinsFrom toOne v := by
  intro π hπ h0 hconf
  have hne := ne_two_of_conforms_toOne hπ hconf (h0 ▸ hv)
  refine ⟨2, even_two, frequently_atTop.mpr fun a => ?_, fun m hm => ?_⟩
  · by_cases ha : π a = 1
    · exact ⟨a, le_rfl, by simp [game, ha]⟩
    · have ha0 : π a = 0 := by have := hne a; omega
      exact ⟨a + 1, Nat.le_succ a, by simp [game, hconf a (by simp [game, ha0]), toOne]⟩
  · obtain ⟨k, hk⟩ := hm.exists
    have := hne k
    simp only [get_map, game] at hk
    omega

/-- `odd` wins from `2` with `stay`. -/
theorem winsFrom_stay : WinsFrom stay (2 : Fin 3) := by
  intro π hπ h0 hconf
  have hconst : ∀ i, π i = 2 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [hconf i (by simp [game, ih]), ih]
      rfl
  refine ⟨3, by decide, Frequently.of_forall fun k => by simp [game, hconst k], fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := hm.exists
  simp only [get_map, game, hconst k] at hk
  omega

/-- `even` has no winning strategy from `2`: against any strategy of `even`, `odd` can stay at
`2` forever, on priority `3`. -/
theorem two_notMem_winningRegion_even : (2 : Fin 3) ∉ game.WinningRegion .even := by
  rintro ⟨σ, hσ⟩
  obtain ⟨n, hn, hfreq, -⟩ := hσ (ωSequence.const 2) (fun _ => by simp [game]) rfl
    (fun i hi => by simp [game] at hi)
  obtain ⟨k, hk⟩ := hfreq.exists
  simp only [get_map, get_const, game] at hk
  subst hk
  exact absurd hn (by decide)

/-- The winning region of `even` is `{0, 1}`. -/
theorem winningRegion_even : game.WinningRegion .even = {0, 1} := by
  ext v
  fin_cases v
  · simpa using ⟨toOne, winsFrom_toOne (by decide)⟩
  · simpa using ⟨toOne, winsFrom_toOne (by decide)⟩
  · simpa using two_notMem_winningRegion_even

/-- The winning region of `odd` is `{2}`. -/
theorem winningRegion_odd : game.WinningRegion .odd = {2} := by
  have hdisj := Set.disjoint_left.mp (disjoint_winningRegion game .even)
  ext v
  fin_cases v
  · simpa using hdisj ⟨toOne, winsFrom_toOne (v := 0) (by decide)⟩
  · simpa using hdisj ⟨toOne, winsFrom_toOne (v := 1) (by decide)⟩
  · simpa using ⟨stay, winsFrom_stay⟩

/-- Positional determinacy turns "`even` has no winning strategy from `2`" into a winning
positional strategy of `odd` from `2`. -/
example : (2 : Fin 3) ∈ game.WinningRegion .odd :=
  (mem_winningRegion_or_mem_winningRegion_opponent game 3
    (fun v => by simp only [game]; omega) 2 .even).resolve_left two_notMem_winningRegion_even

/-- In a pair of strategies covering every position, the strategy of `even` wins from `0` and
`1`, and the strategy of `odd` wins from `2`. -/
theorem winsFrom_of_forall_winsFrom_or_winsFrom (σ : game.PositionalStrategy .even)
    (τ : game.PositionalStrategy .odd) (h : ∀ v, WinsFrom σ v ∨ WinsFrom τ v) :
    WinsFrom σ 0 ∧ WinsFrom σ 1 ∧ WinsFrom τ 2 := by
  have hτ : ∀ v, WinsFrom τ v → v = 2 := fun v hv => by
    have hmem : v ∈ game.WinningRegion .odd := ⟨τ, hv⟩
    rwa [winningRegion_odd] at hmem
  refine ⟨(h 0).resolve_right fun h' => absurd (hτ 0 h') (by decide),
    (h 1).resolve_right fun h' => absurd (hτ 1 h') (by decide),
    (h 2).resolve_left fun h' => two_notMem_winningRegion_even ⟨σ, h'⟩⟩

/-- The strategies that `exists_forall_winsFrom_or_winsFrom` provides win from the positions of
the winning regions computed above. -/
example : ∃ (σ : game.PositionalStrategy .even) (τ : game.PositionalStrategy .odd),
    WinsFrom σ 0 ∧ WinsFrom σ 1 ∧ WinsFrom τ 2 := by
  obtain ⟨σ, τ, h⟩ := exists_forall_winsFrom_or_winsFrom game .even
  exact ⟨σ, τ, winsFrom_of_forall_winsFrom_or_winsFrom σ τ h⟩

/-- A strategy of `even` that wins from `0` moves from `0` to `1`: if it moved to `2`, the play
`0, 2, 2, …`, in which `odd` stays at `2`, would conform to it, and its priorities `1, 3, 3, …`
are all odd. -/
theorem next_zero_of_winsFrom {σ : game.PositionalStrategy .even} (h : WinsFrom σ 0) :
    σ.next 0 = 1 := by
  have hlegal := σ.legal 0 rfl
  simp only [game] at hlegal
  rcases hlegal with ⟨-, h1 | h2⟩ | ⟨h01, -⟩ | ⟨h02, -⟩
  · exact h1
  · exfalso
    have hplay : game.IsPlay (0 ::ω ωSequence.const 2) := by
      intro i
      cases i with
      | zero => simp [game]
      | succ i => simp [game]
    have hconf : Conforms σ (0 ::ω ωSequence.const 2) := by
      intro i hi
      cases i with
      | zero => simpa using h2.symm
      | succ i => simp [game] at hi
    obtain ⟨n, hn, hfreq, -⟩ := h _ hplay rfl hconf
    obtain ⟨k, hk⟩ := hfreq.exists
    cases k with
    | zero =>
      simp [game] at hk
      subst hk
      exact absurd hn (by decide)
    | succ k =>
      simp [game] at hk
      subst hk
      exact absurd hn (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h02 (by decide)

/-- `uniform_positional_determinacy` on this game: every position is in exactly one winning
region; the strategy of `even` that wins from every position of its winning region moves from `0`
to `1`; and every play from `0` that conforms to it stays in that region, never visiting `2`. -/
example : (∀ v, Xor (v ∈ game.WinningRegion .even) (v ∈ game.WinningRegion .odd)) ∧
    ∃ σ : game.PositionalStrategy .even, σ.next 0 = 1 ∧
      ∀ π, game.IsPlay π → π 0 = 0 → Conforms σ π → ∀ i, π i ≠ 2 := by
  obtain ⟨hxor, hσ, hkeep⟩ := uniform_positional_determinacy game
  obtain ⟨σ, hσ⟩ := hσ .even
  have h0 : WinsFrom σ 0 := hσ 0 (by simp [winningRegion_even])
  refine ⟨hxor, σ, next_zero_of_winsFrom h0, fun π hπ hπ0 hconf i h2 => ?_⟩
  have hmem := hkeep .even σ 0 h0 π hπ hπ0 hconf i
  rw [winningRegion_even, h2] at hmem
  simp at hmem

/-- The theorem applies to games whose positions form a type in `Type`. -/
example : ∀ {Pos : Type} [Finite Pos] (G : ParityGame Pos) (d : ℕ)
    (_hd : ∀ v, G.priority v ≤ d) (v : Pos) (p : Player),
    v ∈ G.WinningRegion p ∨ v ∈ G.WinningRegion p.opponent :=
  mem_winningRegion_or_mem_winningRegion_opponent

end Cslib.Games.ParityGame.DeterminacyTests
