/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.UnilateralPath
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The four-corner criterion for exact potential games

Let `cost i s` be the cost of player `i` at profile `s`. For distinct players `i` and `j`,
choose actions `a : S i` and `b : S j`. Around the rectangle
`s → update s i a → update (update s i a) j b → update s j b → s`,
`rectangleSum cost s i j a b` adds four signed cost differences: after minus before, for players
`i`, `j`, `i`, and `j` in that order. If either player keeps its action, some corners coincide
and the sum is zero. If both change actions, the rectangle is a closed four-step unilateral path.

Monderer and Shapley (1996, §2, Corollary 2.9, deduced from Theorem 2.8) allow finitely many
players with arbitrary nonempty strategy sets. An exact potential exists if and only if every
rectangle sum vanishes. The proof here also covers empty action types.

Necessity is a telescoping sum. For sufficiency, fix a base profile `z`; adding the players one at
a time, a potential `Ψ` that is exact for the players of a finite set `T` is extended to
`insert k T` by `Φ s = Ψ (update s k (z k)) + cost k s - cost k (update s k (z k))`, that is, by
first moving `k` back to its base action. Exactness of `Φ` for the new player `k` is immediate,
and for an old player `i` it is exactly the rectangle through `update s k (z k)` spanned by `i`
and `k`.

## Main definitions

* `rectangleSum cost s i j a b`: the oriented four-corner sum of own-cost differences.
* `RectangleCondition cost`: every rectangle sum with `i ≠ j` vanishes.
* `rectanglePath s hij a b ha hb`: a genuine rectangle as a closed `UnilateralPath` of four
  steps.

## Main results

* `IsExactPotential.rectangleSum_eq_zero`: exact potential games satisfy the criterion.
* `neg_pathIntegral_rectanglePath`, `rectangleCondition_iff_pathIntegral`: rectangle sums are
  the cost path integrals of the rectangle paths, so the criterion says that every genuine
  rectangle path has path integral zero.
* `exists_isExactPotential_of_rectangleCondition`: with finitely many players the criterion
  produces an exact potential.
* `exists_isExactPotential_iff_rectangleCondition`: Monderer–Shapley, Corollary 2.9.

## References

* D. Monderer and L. S. Shapley, "Potential games", Games Econom. Behav. 14 (1996),
  124–143, §2, Theorem 2.8 and Corollary 2.9.
-/

namespace MathlibExt.GameTheory.PotentialGame

open Function

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*}

/-- **Rectangle sum** (Monderer–Shapley 1996, Corollary 2.9). For the sequence
`s → update s i a → update (update s i a) j b → update s j b → s`, sum the signed cost changes
of players `i`, `j`, `i`, and `j`, respectively. This sum is defined even when corners coincide.
If `i ≠ j`, `a ≠ s i`, and `b ≠ s j`, it is the cost integral of a four-step unilateral path. -/
def rectangleSum (cost : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) (i j : ι) (a : S i) (b : S j) :
    ℝ :=
  (cost i (update s i a) - cost i s) +
    (cost j (update (update s i a) j b) - cost j (update s i a)) +
    (cost i (update s j b) - cost i (update (update s i a) j b)) +
    (cost j s - cost j (update s j b))

/-- **Four-corner criterion.** Every rectangle spanned by two distinct players has rectangle sum
zero. -/
def RectangleCondition (cost : ι → (∀ i, S i) → ℝ) : Prop :=
  ∀ (s : ∀ i, S i) (i j : ι), i ≠ j → ∀ (a : S i) (b : S j), rectangleSum cost s i j a b = 0

variable {cost : ι → (∀ i, S i) → ℝ} {Φ : (∀ i, S i) → ℝ}

/-- **Degenerate rectangles.** If player `i` does not actually change its action, the rectangle
sum vanishes for every game. -/
theorem rectangleSum_self_left (cost : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) (i j : ι) (b : S j) :
    rectangleSum cost s i j (s i) b = 0 := by
  unfold rectangleSum
  rw [update_eq_self]
  ring

/-- **Degenerate rectangles.** If player `j` does not actually change its action, the rectangle
sum vanishes for every game. -/
theorem rectangleSum_self_right (cost : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) {i j : ι}
    (hij : i ≠ j) (a : S i) : rectangleSum cost s i j a (s j) = 0 := by
  have e : update (update s i a) j (s j) = update s i a := by
    funext l
    by_cases hl : l = j
    · subst hl
      rw [update_self, update_of_ne hij.symm]
    · rw [update_of_ne hl]
  unfold rectangleSum
  rw [e, update_eq_self]
  ring

/-- **The rectangle as a unilateral path.** When both players genuinely change their actions, the
rectangle through `s` is the four-step closed path
`s → update s i a → update (update s i a) j b → update s j b → s` with movers `i, j, i, j`. -/
def rectanglePath (s : ∀ i, S i) {i j : ι} (hij : i ≠ j) (a : S i) (b : S j) (ha : a ≠ s i)
    (hb : b ≠ s j) : UnilateralPath S 4 where
  profile := ![s, update s i a, update (update s i a) j b, update s j b, s]
  mover := ![i, j, i, j]
  step k := by
    fin_cases k
    · exact ⟨by simpa using ha, fun l hl => by simp [update_of_ne (show l ≠ i from hl)]⟩
    · exact ⟨by simpa [update_of_ne hij.symm] using hb,
        fun l hl => by simp [update_of_ne (show l ≠ j from hl)]⟩
    · refine ⟨by simpa [update_of_ne hij] using ha.symm, fun l hl => ?_⟩
      by_cases hlj : l = j
      · subst hlj
        simp
      · simp [update_of_ne hlj, update_of_ne (show l ≠ i from hl)]
    · exact ⟨by simpa using hb.symm, fun l hl => by simp [update_of_ne (show l ≠ j from hl)]⟩

theorem rectanglePath_isClosed (s : ∀ i, S i) {i j : ι} (hij : i ≠ j) (a : S i) (b : S j)
    (ha : a ≠ s i) (hb : b ≠ s j) : (rectanglePath s hij a b ha hb).IsClosed := by
  simp [UnilateralPath.IsClosed, rectanglePath]

/-- **Rectangle sums are cost path integrals.** In a strategic game whose payoffs are the negated
costs, the negative path integral of the rectangle path is its rectangle sum. -/
theorem neg_pathIntegral_rectanglePath (G : StrategicGame ι S)
    (hG : ∀ i s, G.payoff i s = -cost i s) (s : ∀ i, S i) {i j : ι} (hij : i ≠ j) (a : S i)
    (b : S j) (ha : a ≠ s i) (hb : b ≠ s j) :
    -(rectanglePath s hij a b ha hb).pathIntegral G = rectangleSum cost s i j a b := by
  rw [UnilateralPath.neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost _ G cost hG,
    Fin.sum_univ_four]
  simp [rectanglePath, rectangleSum]

/-- **The criterion through path integrals.** In a strategic game whose payoffs are the negated
costs, the four-corner criterion says exactly that every genuine rectangle path has path
integral zero. -/
theorem rectangleCondition_iff_pathIntegral (G : StrategicGame ι S)
    (hG : ∀ i s, G.payoff i s = -cost i s) :
    RectangleCondition cost ↔ ∀ (s : ∀ i, S i) (i j : ι) (hij : i ≠ j) (a : S i) (b : S j)
      (ha : a ≠ s i) (hb : b ≠ s j), (rectanglePath s hij a b ha hb).pathIntegral G = 0 := by
  constructor
  · intro h s i j hij a b ha hb
    have := neg_pathIntegral_rectanglePath G hG s hij a b ha hb
    rw [h s i j hij a b] at this
    linarith
  · intro h s i j hij a b
    by_cases ha : a = s i
    · subst ha
      exact rectangleSum_self_left cost s i j b
    by_cases hb : b = s j
    · subst hb
      exact rectangleSum_self_right cost s hij a
    rw [← neg_pathIntegral_rectanglePath G hG s hij a b ha hb, h s i j hij a b ha hb, neg_zero]

/-- **Reversing the orientation.** Traversing the same rectangle in the opposite direction,
first by `j` and then by `i`, negates the rectangle sum. -/
theorem rectangleSum_swap (cost : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) {i j : ι} (hij : i ≠ j)
    (a : S i) (b : S j) : rectangleSum cost s j i b a = -rectangleSum cost s i j a b := by
  unfold rectangleSum
  rw [update_comm hij.symm]
  ring

/-- **Rectangles of an exact potential game vanish.** Each of the four own-cost differences equals
the corresponding change of the potential, and the four differences telescope. -/
theorem IsExactPotential.rectangleSum_eq_zero (hΦ : IsExactPotential cost Φ) (s : ∀ i, S i)
    {i j : ι} (hij : i ≠ j) (a : S i) (b : S j) : rectangleSum cost s i j a b = 0 := by
  have h₁ := hΦ s i a
  have h₂ := hΦ (update s i a) j b
  have h₃ := hΦ (update s j b) i a
  have h₄ := hΦ s j b
  rw [update_comm hij.symm] at h₃
  unfold rectangleSum
  linarith

/-- If `Φ` is an exact potential for the costs, then the four signed own-cost differences
sum to zero around every rectangle spanned by two distinct players. This direction needs no
finiteness assumption (Monderer–Shapley 1996, Corollary 2.9). -/
theorem IsExactPotential.rectangleCondition (hΦ : IsExactPotential cost Φ) :
    RectangleCondition cost :=
  fun s _ _ hij a b => hΦ.rectangleSum_eq_zero s hij a b

/-- **Partial potentials.** Under the four-corner criterion, for every base profile `z` and
every finite set `T` of players there is a function on profiles whose changes match the own-cost
changes of every unilateral deviation by a player of `T`. -/
theorem RectangleCondition.exists_potential_on (h : RectangleCondition cost) (z : ∀ i, S i)
    (T : Finset ι) : ∃ Ψ : (∀ i, S i) → ℝ, ∀ i ∈ T, ∀ (s : ∀ i, S i) (a : S i),
      cost i (update s i a) - cost i s = Ψ (update s i a) - Ψ s := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k T hk ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    refine ⟨fun s => Ψ (update s k (z k)) + (cost k s - cost k (update s k (z k))), ?_⟩
    intro i hi s a
    obtain rfl | hi := Finset.mem_insert.1 hi
    · simp only [update_idem]
      ring
    · have hik : i ≠ k := fun hik => hk (hik ▸ hi)
      have e₁ : update (update s i a) k (z k) = update (update s k (z k)) i a :=
        update_comm hik a (z k) s
      have e₂ : update (update (update s k (z k)) i a) k (s k) = update s i a := by
        rw [update_comm hik, update_idem, update_eq_self]
      have e₃ : update (update s k (z k)) k (s k) = s := by
        rw [update_idem, update_eq_self]
      have h₁ := hΨ i hi (update s k (z k)) a
      have h₂ := h (update s k (z k)) i k hik a (s k)
      rw [rectangleSum, e₂, e₃] at h₂
      simp only [e₁]
      linarith

/-- **Sufficiency of the four-corner criterion** (Monderer–Shapley 1996, Corollary 2.9). With
finitely many players, if every rectangle sum vanishes then the game has an exact potential.
No finiteness or nonemptiness of the action types is needed. -/
theorem exists_isExactPotential_of_rectangleCondition [Finite ι]
    (h : RectangleCondition cost) : ∃ Φ : (∀ i, S i) → ℝ, IsExactPotential cost Φ := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty (∀ i, S i) with hS | hS
  · exact ⟨0, fun s => isEmptyElim s⟩
  · obtain ⟨z⟩ := hS
    obtain ⟨Ψ, hΨ⟩ := h.exists_potential_on z Finset.univ
    exact ⟨Ψ, fun s i a => hΨ i (Finset.mem_univ i) s a⟩

/-- **Four-corner characterization of exact potential games** (Monderer–Shapley 1996, §2,
Corollary 2.9). A game with finitely many players has an exact potential if and only if, for all
distinct players `i` and `j`, every profile and all actions of `i` and `j`, the oriented sum of the
four own-cost differences around the corresponding rectangle vanishes. -/
theorem exists_isExactPotential_iff_rectangleCondition [Finite ι] :
    (∃ Φ : (∀ i, S i) → ℝ, IsExactPotential cost Φ) ↔ RectangleCondition cost :=
  ⟨fun ⟨_, hΦ⟩ => hΦ.rectangleCondition, exists_isExactPotential_of_rectangleCondition⟩

end MathlibExt.GameTheory.PotentialGame
