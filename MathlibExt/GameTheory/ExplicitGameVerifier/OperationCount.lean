/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExplicitGameVerifier.Shared
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # Arithmetic operation counts for the shared verifier

These bounds are on a rational-operation tally for the shared scoring
schedule, not on instrumented executions or bit-machine time. Packet
decoding and validation, including normalization checks, are excluded.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GameTheory.ExplicitGame

/-- The prefix traversal performs one multiplication for each edge: each
first action costs one multiplication and a full traversal of the suffix.

Derived here from the recursion of `prefixMass`.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
def prefixMultiplications : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _n + 1, m => m 0 * (1 + prefixMultiplications (m ∘ Fin.succ))

/-- With at least two children at each level, the number of prefix
multiplications plus two is at most twice the number of leaves.

Derived here by induction on the number of opponents. The zero-opponent
case has one empty profile and needs no multiplication.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem prefixMultiplications_bound {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 2 ≤ m i) :
    prefixMultiplications m + 2 ≤ 2 * ∏ i, m i := by
  induction n with
  | zero => simp [prefixMultiplications]
  | succ n ih =>
    have hs := ih (m ∘ Fin.succ) (fun i => hm i.succ)
    have hh := hm 0
    rw [prefixMultiplications, Fin.prod_univ_succ]
    calc
      m 0 * (1 + prefixMultiplications (m ∘ Fin.succ)) + 2 ≤
          m 0 * (prefixMultiplications (m ∘ Fin.succ) + 2) := by nlinarith
      _ ≤ m 0 * (2 * ∏ i : Fin n, m i.succ) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

/-- The shared traversal emits exactly one entry per opponent profile,
including one empty profile for a sole player.

Derived here by counting the children at each level of the traversal.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem length_prefixMass {n : ℕ} (m : Fin n → ℕ) (w : (i : Fin n) → Fin (m i) → ℚ)
    (p : ℚ) : (prefixMass m w p).length = ∏ i, m i := by
  induction n generalizing p with
  | zero => simp [prefixMass]
  | succ n ih =>
    simp only [prefixMass, List.length_flatMap, List.map_ofFn, Function.comp_apply,
      List.length_map, ih, List.sum_ofFn, Fin.prod_univ_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

/-- The number of candidate pure deviations (one for every player and pure
action). This is the number of gain comparisons in a full pass, not in an
execution that stops early. The tolerance sign check is separate.

Derived here by counting the dependent list of actions by player.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem card_pureDeviation (G : ExplicitGame) :
    Fintype.card (Σ i, G.Strategy i) = ∑ i, G.numStrategies i := by
  simp [Fintype.card_sigma]

/-- Closed-form rational-operation tally for the shared scoring schedule
of one player: one opponent-prefix traversal, a multiplication and an
accumulation per payoff entry, a multiplication and an accumulation per
action for the baseline, one addition of epsilon, and one comparison per
candidate deviation in a full pass. Accumulations start at zero.

Derived here from the schedule in `deviationRow` and `checkShared`: the
opponent weights are shared across actions, and the cached scores are reused
for averaging and comparison. This is not an instrumented evaluator count.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
def sharedRowOperations {n : ℕ} (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  prefixMultiplications (m ∘ i.succAbove) +
    2 * (m i * ∏ j, m (i.succAbove j)) + 3 * m i + 1

/-- Eight times the number of pure profiles bounds the rational-operation
tally for one row under the page's radix premise.

Derived here because every player contributes at least two actions and
there is at least one opponent profile, also when there are no opponents.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem sharedRowOperations_bound {n : ℕ} (m : Fin (n + 1) → ℕ) (hm : ∀ i, 2 ≤ m i)
    (i : Fin (n + 1)) : sharedRowOperations m i ≤ 8 * ∏ j, m j := by
  rw [sharedRowOperations, Fin.prod_univ_succAbove m i]
  let q := ∏ j, m (i.succAbove j)
  have hq : 0 < q := Finset.prod_pos fun j _ => by have := hm (i.succAbove j); omega
  have hc := prefixMultiplications_bound (m ∘ i.succAbove) (fun j => hm (i.succAbove j))
  have h : 2 ≤ m i := hm i
  change prefixMultiplications (m ∘ i.succAbove) + 2 ≤ 2 * q at hc
  change prefixMultiplications (m ∘ i.succAbove) + 2 * (m i * q) + 3 * m i + 1 ≤ 8 * (m i * q)
  have h1 := Nat.mul_le_mul_left (m i) (show 1 ≤ q by omega)
  have h2 := Nat.mul_le_mul_right q (show 1 ≤ m i by omega)
  nlinarith

/-- The sum of the per-player rational-operation tallies plus one for the
tolerance sign check is at most `1 + 8 * players * profiles`. The tally
excludes packet decoding and validation, including rational normalization
checks. The theorem bounds the formula, not evaluator or compiler cost.

Derived here by summing the per-player bound.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem sharedOperations_bound {n : ℕ} (m : Fin (n + 1) → ℕ) (hm : ∀ i, 2 ≤ m i) :
    1 + ∑ i, sharedRowOperations m i ≤ 1 + 8 * ((n + 1) * ∏ j, m j) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (n + 1), 8 * ∏ j, m j :=
      Finset.sum_le_sum fun i _ => sharedRowOperations_bound m hm i
    _ = _ := by simp; ring

/-- If each opponent product is recomputed at every payoff entry, instead
of reusing prefix weights, the multiplication count to make such products
is `players * (players - 1) * profiles` (charging from an initial accumulator
of one). This includes no payoff multiplication or comparisons.

Derived here by counting the opponent factors independently at every entry.
A version caching the whole opponent row before scoring actions instead
counts `(players - 1) * ∑ i, profiles / strategies(i)` before scoring.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem recomputedMultiplications_eq (G : ExplicitGame) :
    (∑ _i : Fin G.numPlayers, ∑ _s : G.Profile, (G.numPlayers - 1)) =
      G.numPlayers * (G.numPlayers - 1) * ∏ i, G.numStrategies i := by
  simp [G.card_profile]
  ring

end MathlibExt.GameTheory.ExplicitGame
