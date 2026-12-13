/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A common flat surcharge for every traffic population -/

@[expose] public section
namespace MathlibExt.GameTheory.FlatTollLattice

/-- **Agreement of a driver's private and social comparisons.** One road has delay
one per user and the other has delay $b$ per user. Suppose choosing the first would
put $i$ people there and choosing the second would put $j$ people there, counting the
driver in either case. Both counts are positive integers. A real flat surcharge $t$
on the first road changes the private comparison. Take the marginal total delays to
be $2i-1$ and $b(2j-1)$. Agreement requires both weak orderings, preserving ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, concerns drivers' route
choices. The population-independent surcharge test is specified here. -/
def aligned (b : ℕ) (t : ℝ) (i j : ℕ) :=
  ((i : ℝ) + t≤b * j ↔ 2 * (i : ℝ) - 1≤b * (2 * (j : ℝ) - 1)) ∧
    ((b : ℝ) * j ≤ i + t ↔ b * (2 * (j : ℝ) - 1)≤2 * (i : ℝ) - 1)

/-- **An integer road load can pin down a flat toll or leave an interval.**
 For any nonnegative integer $m$ and real surcharge $t$, require agreement
at every pair of positive integer occupancies, with no upper bound on population. For
second-road slope $2m+1$ this holds precisely at $t=m$; for slope $2m+2$ it holds
throughout the open interval $(m,m+1)$ and nowhere else. For either slope the entire
condition can already be tested with second-road occupancy one and first-road
occupancies $m+1$ and $m+2$. The odd case needs just the first of those probes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, describes congestion
costs. The parity distinction and finite toll identification test are derived here. -/
theorem tariffs (m : ℕ) (t : ℝ) :
    let all := fun b => ∀ i j : ℕ, 0 < i → 0 < j → aligned b t i j
    ((all (2 * m + 1) ↔ t=m) ∧ (aligned (2 * m + 1) t (m + 1) 1 ↔ t=m)) ∧
      (all (2 * m + 2) ↔ t ∈ Set.Ioo (m : ℝ) (m + 1)) ∧
      (aligned (2 * m + 2) t (m + 1) 1 ∧ aligned (2 * m + 2) t (m + 2) 1 ↔
        t ∈ Set.Ioo (m : ℝ) (m + 1)) := by
  intro all
  have criterion b i j : aligned b t i j ↔
      let z : ℝ := (b : ℝ) * j - i
      (t≤z ↔ ((b : ℝ) - 1) / 2≤z) ∧ (z≤t ↔ z≤((b : ℝ) - 1) / 2) := by
    dsimp [aligned]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> constructor <;> intro a
    all_goals first | linarith only [a, h.1 (by linarith only [a])] |
      linarith only [a, h.2 (by linarith only [a])] |
      linarith only [a, k.1 (by linarith only [a])] |
      linarith only [a, k.2 (by linarith only [a])]
  have odd i j (e : t=m) : aligned (2 * m + 1) t i j := by
    rw [criterion, e]; push_cast; ring_nf; simp
  have one (h : aligned (2 * m + 1) t (m + 1) 1) : t=m := by
    rw [criterion] at h; push_cast at h; ring_nf at h
    exact le_antisymm (h.1.2 le_rfl) (h.2.2 le_rfl)
  have even i j (box : t ∈ Set.Ioo (m : ℝ) (m + 1)) : aligned (2 * m + 2) t i j := by
    rw [criterion]; let z : ℤ := (2 * (m:ℤ) + 2) * j - i
    have eq : ((2 * m + 2 : ℕ) : ℝ) * j - i=(z : ℝ) := by dsimp [z]; push_cast; ring
    rw [eq]; push_cast
    rcases le_or_gt z (m:ℤ) with lo|hi
    · have a : (z : ℝ)≤m := by exact_mod_cast lo
      exact ⟨iff_of_false (by linarith only [a, box.1]) (by linarith only [a]),
        iff_of_true (by linarith only [a, box.1]) (by linarith only [a])⟩
    · have a : (m : ℝ) + 1≤z := by exact_mod_cast (show (m:ℤ) + 1≤z by omega)
      exact ⟨iff_of_true (by linarith only [a, box.2]) (by linarith only [a]),
        iff_of_false (by linarith only [a, box.2]) (by linarith only [a])⟩
  have two (h : aligned (2 * m + 2) t (m + 1) 1) (g : aligned (2 * m + 2) t (m + 2) 1) :
      t ∈ Set.Ioo (m : ℝ) (m + 1) := by
    rw [criterion] at h g; push_cast at h g
    constructor
    · by_contra! no; have a := g.1.1 (by linarith only [no]); linarith only [a]
    · by_contra! no; have a := h.2.1 (by linarith only [no]); linarith only [a]
  exact ⟨⟨⟨fun h => one (h _ _ (by omega) (by decide)), fun e i j _ _ => odd i j e⟩,
    ⟨one, fun e => odd _ _ e⟩⟩,
    ⟨fun h => two (h _ _ (by omega) (by decide)) (h _ _ (by omega) (by decide)),
      fun e i j _ _ => even i j e⟩,⟨fun h => two h.1 h.2, fun e => ⟨even _ _ e, even _ _ e⟩⟩⟩

end MathlibExt.GameTheory.FlatTollLattice
