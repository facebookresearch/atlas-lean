/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720CycleSizeRamseySubquadraticHolds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for subquadratic size Ramsey numbers of cycles

We colour the host graphs by the parity of the endpoints of each edge. A graph whose edges all
join vertices of different parities is two-colourable, so it contains no odd cycle. Colouring red
the host edges joining different parities forces the blue alternative of the theorem, and
colouring red the host edges joining equal parities forces the red alternative. Either way, for
odd `n` the host edges joining vertices of equal parity contain a `C_n`. The last test takes
`ε = 1 / 100`.
-/

namespace MathlibExtTest.GraphTheory.SizeRamseyPathsCyclesErdosProblem720CycleSizeRamseySubquadraticHolds

open Filter SimpleGraph
open MathlibExt.GraphTheory.SizeRamseyPathsCyclesErdosProblem720Wanted

/-- Two vertices of `Fin N` are adjacent iff their indices have different parities. -/
private def parityGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- A subgraph of `parityGraph N` contains no cycle of odd length. -/
private theorem not_isContained_of_le_parityGraph {N n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {G : SimpleGraph (Fin N)} (hG : G ≤ parityGraph N) : ¬ (cycleGraph n).IsContained G := by
  rw [cycleGraph_isContained_iff (by omega)]
  rintro ⟨v, p, -, hp⟩
  let c : G.Coloring Bool := Coloring.mk (fun u => decide (u.val % 2 = 0)) (by
    intro u w huw
    have h : u.val % 2 ≠ w.val % 2 := hG huw
    simp only [ne_eq, decide_eq_decide]
    omega)
  have h := (c.odd_length_iff_not_congr p).1 (hp ▸ hodd)
  exact (iff_not_self h.symm).elim

/-- Red edges join vertices of different parities, so the monochromatic odd cycle is blue: it
uses only host edges joining vertices of equal parity. -/
theorem odd_cycle_sameParity_via_blue (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
      (H.edgeSet.ncard : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧ (cycleGraph n).IsContained (H \ parityGraph N) := by
  filter_upwards [cycleSizeRamseySubquadratic_holds ε hε, eventually_ge_atTop 3]
    with n hn h3 hodd
  obtain ⟨N, H, hE, hR⟩ := hn
  refine ⟨N, H, hE, ?_⟩
  rcases hR (H ⊓ parityGraph N) inf_le_left with h | h
  · exact absurd h (not_isContained_of_le_parityGraph h3 hodd inf_le_right)
  · rwa [sdiff_inf_self_left] at h

/-- Red edges join vertices of equal parity and blue edges join vertices of different parities,
so the monochromatic odd cycle is red. -/
theorem odd_cycle_sameParity_via_red (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
      (H.edgeSet.ncard : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧ (cycleGraph n).IsContained (H \ parityGraph N) := by
  filter_upwards [cycleSizeRamseySubquadratic_holds ε hε, eventually_ge_atTop 3]
    with n hn h3 hodd
  obtain ⟨N, H, hE, hR⟩ := hn
  refine ⟨N, H, hE, ?_⟩
  rcases hR (H \ parityGraph N) sdiff_le with h | h
  · exact h
  · rw [sdiff_sdiff_right_self] at h
    exact absurd h (not_isContained_of_le_parityGraph h3 hodd inf_le_right)

/-- With `ε = 1 / 100`: for all large odd `n`, some graph with at most `n² / 100` edges has a
`C_n` among its edges joining vertices of equal parity. -/
example : ∀ᶠ n : ℕ in atTop, Odd n → ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
    (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 / 100 ∧
      (cycleGraph n).IsContained (H \ parityGraph N) := by
  filter_upwards [odd_cycle_sameParity_via_blue (1 / 100) (by norm_num)] with n hn hodd
  obtain ⟨N, H, hE, h⟩ := hn hodd
  exact ⟨N, H, by simpa [div_eq_inv_mul, one_div] using hE, h⟩

end MathlibExtTest.GraphTheory.SizeRamseyPathsCyclesErdosProblem720CycleSizeRamseySubquadraticHolds
