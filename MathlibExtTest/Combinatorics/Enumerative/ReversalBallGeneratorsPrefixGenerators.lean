/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReversalBallGeneratorsPrefixGenerators

/-!
# Tests for the prefix-reversal generators

The flip of length `3` sorts `3 2 1 4 5` in one prefix reversal, so it lies in the grid of the
unique generator of radius `1`; no single flip sorts `1 3 2`, so it lies in no such grid. The empty
permutation lies in a grid for every radius, there are `3! = 6` generators of radius `3`, and the
generator `1⁻2⁺` of radius `1` is clean and sorted by one prefix reversal but not by none.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement problems:
the reversal model*, Discrete Applied Mathematics 279 (2020), 34–48; arXiv:1903.08774,
Section 3.1 (Theorems 3.2–3.3 and the generators for `k ≤ 3`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.ReversalBallGeneratorsPrefixGenerators

open ReversalPattern
open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping (PancakeFlippingFeasible)

-- One flip of length `3` sorts `3 2 1 4 5`.
example : PancakeFlippingFeasible ([3, 2, 1, 4, 5], 1) := ⟨[3], by decide, by decide, by decide⟩

-- No single flip sorts `1 3 2`.
example : ¬ PancakeFlippingFeasible ([1, 3, 2], 1) := by
  rintro ⟨rs, hlen, hrs, hfold⟩
  match rs, hlen, hrs, hfold with
  | [], _, _, h => exact absurd h (by decide)
  | [r], _, hr, h =>
    obtain ⟨h1, h2⟩ := hr r (by simp)
    simp only [List.length_cons, List.length_nil] at h2
    obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals exact absurd h (by decide)
  | _ :: _ :: _, h, _, _ => simp at h

-- The one-line notation `3 2 1 4 5` lies in the grid of the unique generator of radius `1`.
example : ∃ G : Finset Peg, G.card = 1 ∧ ∃ p ∈ G, p.InGrid (Equiv.swap (0 : Fin 5) 2) := by
  obtain ⟨G, hG, -, hgrid⟩ := prefix_generators 1
  exact ⟨G, by simpa using hG, (hgrid 5 _).mp ⟨[3], by decide, by decide, by decide⟩⟩

-- The one-line notation `1 3 2` lies in no grid of a generator of radius `1`.
example : ∃ G : Finset Peg, G.card = 1 ∧ ¬ ∃ p ∈ G, p.InGrid (Equiv.swap (1 : Fin 3) 2) := by
  obtain ⟨G, hG, -, hgrid⟩ := prefix_generators 1
  refine ⟨G, by simpa using hG, fun h => ?_⟩
  obtain ⟨rs, hlen, hrs, hfold⟩ := (hgrid 3 _).mpr h
  have e : List.ofFn (fun i => ((Equiv.swap (1 : Fin 3) 2) i).val + 1) = [1, 3, 2] := by decide
  rw [e] at hlen hrs hfold
  match rs, hlen, hrs, hfold with
  | [], _, _, h => exact absurd h (by decide)
  | [r], _, hr, h =>
    obtain ⟨h1, h2⟩ := hr r (by simp)
    simp only [List.length_cons, List.length_nil] at h2
    obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals exact absurd h (by decide)
  | _ :: _ :: _, h, _, _ => simp at h

-- The empty permutation lies in the grid of some generator, for every radius.
example (k : ℕ) : ∃ G : Finset Peg, G.card = k.factorial ∧
    ∃ p ∈ G, p.InGrid (1 : Equiv.Perm (Fin 0)) := by
  obtain ⟨G, hG, -, hgrid⟩ := prefix_generators k
  exact ⟨G, hG, (hgrid 0 1).mp ⟨[], by simp, by simp, by simp⟩⟩

-- There are `3! = 6` maximal clean compact pegs in the prefix ball of radius `3`.
example : ∃ G : Finset Peg, G.card = 6 ∧
    ∀ p, p ∈ G ↔ Maximal (fun q : Peg => q.Clean ∧ q.InBall .initial 3) p := by
  obtain ⟨G, hG, hmem, -⟩ := prefix_generators 3
  exact ⟨G, by simpa [Nat.factorial] using hG, hmem⟩

-- The generator `1⁻2⁺` of radius `1` is clean, in the ball of radius `1` and not of radius `0`.
example : (⟨2, 1, ![-1, 1]⟩ : Peg).Clean ∧ (⟨2, 1, ![-1, 1]⟩ : Peg).InBall .initial 1 ∧
    ¬ (⟨2, 1, ![-1, 1]⟩ : Peg).InBall .initial 0 := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.ReversalBallGeneratorsPrefixGenerators
