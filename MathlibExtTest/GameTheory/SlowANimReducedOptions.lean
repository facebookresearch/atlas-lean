/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.GameTheory.SlowANimReducedOptions

open MetaMathlibExt

private abbrev oddPiles {n : ℕ} (p : Fin n → ℕ) :=
  (Finset.univ.filter fun i => Odd (p i)).card

-- The s = o = 0 case of the no-P-to-P argument in Dufour and Heubach, Theorem 6:
-- after a reduction move the new point is on the diagonal (i, i + 2), strictly above
-- the s < n - 2 triangle and before the middle row.
example {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) (hp : SlowANimReduced {n - 1} p)
    (S : Finset (Fin n)) (hS : S.card = n - 1) (hpos : ∀ i ∈ S, 1 ≤ p i)
    (hnr : ¬ SlowANimReduced {n - 1} (slowANimAfter p S))
    (hs : (∑ i, p i) % (2 * (n - 1)) = 0) (ho : oddPiles p = 0) :
    let r := slowANimReduction {n - 1} (slowANimAfter p S)
    let u := (∑ i, r i) % (2 * (n - 1))
    u < n - 2 ∧ oddPiles r = u + 2 := by
  have opts := slowANim_n_sub_one_option_of_not_reduced n hn p hp S hS hpos hnr
  dsimp only at opts ⊢
  obtain ⟨_, bound, residue, odds⟩ := (opts.2.2.2 (by simp [hs])).2.1 hs
  let T := Finset.univ.filter fun i => p i = Finset.univ.sup p
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ ne p
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
  change T.card ≤ n - 2 at bound
  change oddPiles _ = n - oddPiles p - T.card at odds
  rw [ho, Nat.sub_zero] at odds
  rw [residue, odds]
  change n - 1 - 1 - T.card < n - 2 ∧ n - T.card = n - 1 - 1 - T.card + 2
  omega

-- Nonzero surplus, lower and upper residue halves. The omitted pile is maximal in both.
example : slowANimReduction {2} (slowANimAfter (![1, 2, 2] : Fin 3 → ℕ) {0, 1}) = ![0, 1, 1] := by
  let p : Fin 3 → ℕ := ![1, 2, 2]
  let S : Finset (Fin 3) := {0, 1}
  have hp : SlowANimReduced {2} p := (slowANimReduced_iff_nirb 3 {2} (by decide) (by decide) p).2
    (by decide)
  have hq : ¬ SlowANimReduced {2} (slowANimAfter p S) := by
    rw [slowANimReduced_iff_nirb 3 {2} (by decide) (by decide)]; decide
  have h := slowANim_n_sub_one_option_of_not_reduced 3 (by decide) p hp S (by decide) (by decide) hq
  exact (h.2.2.1 (by decide)).1.trans (by decide)

example : slowANimReduction {2} (slowANimAfter (![1, 1, 1] : Fin 3 → ℕ) {0, 1}) = ![0, 0, 0] := by
  let p : Fin 3 → ℕ := ![1, 1, 1]
  let S : Finset (Fin 3) := {0, 1}
  have hp : SlowANimReduced {2} p := (slowANimReduced_iff_nirb 3 {2} (by decide) (by decide) p).2
    (by decide)
  have hq : ¬ SlowANimReduced {2} (slowANimAfter p S) := by
    rw [slowANimReduced_iff_nirb 3 {2} (by decide) (by decide)]; decide
  have h := slowANim_n_sub_one_option_of_not_reduced 3 (by decide) p hp S (by decide) (by decide) hq
  exact (h.2.2.1 (by decide)).1.trans (by decide)

-- At zero surplus both tied maxima, including the one played, lose two tokens.
-- The s = 0 and s = k endpoints have opposite maximum parity.
example : slowANimReduction {3} (slowANimAfter (![1, 3, 4, 4] : Fin 4 → ℕ) {0, 1, 2}) =
    ![0, 2, 2, 2] := by
  let p : Fin 4 → ℕ := ![1, 3, 4, 4]
  let S : Finset (Fin 4) := {0, 1, 2}
  have hp : SlowANimReduced {3} p := (slowANimReduced_iff_nirb 4 {3} (by decide) (by decide) p).2
    (by decide)
  have hq : ¬ SlowANimReduced {3} (slowANimAfter p S) := by
    rw [slowANimReduced_iff_nirb 4 {3} (by decide) (by decide)]; decide
  have h := slowANim_n_sub_one_option_of_not_reduced 4 (by decide) p hp S (by decide) (by decide) hq
  exact (h.2.2.2 (by decide)).1.trans (by decide)

example : slowANimReduction {3} (slowANimAfter (![1, 2, 3, 3] : Fin 4 → ℕ) {0, 1, 2}) =
    ![0, 1, 1, 1] := by
  let p : Fin 4 → ℕ := ![1, 2, 3, 3]
  let S : Finset (Fin 4) := {0, 1, 2}
  have hp : SlowANimReduced {3} p := (slowANimReduced_iff_nirb 4 {3} (by decide) (by decide) p).2
    (by decide)
  have hq : ¬ SlowANimReduced {3} (slowANimAfter p S) := by
    rw [slowANimReduced_iff_nirb 4 {3} (by decide) (by decide)]; decide
  have h := slowANim_n_sub_one_option_of_not_reduced 4 (by decide) p hp S (by decide) (by decide) hq
  exact (h.2.2.2 (by decide)).1.trans (by decide)
