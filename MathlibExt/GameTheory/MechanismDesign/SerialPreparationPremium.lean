/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Ordering two contingent preparation costs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SerialPreparationPremium

/-- **Continuation value before one required preparation stage.** If passing a stage
is worth $z≥0$, its success probability $e$ costs $ce^2/2$, with $0≤e≤1$ and $c>0$.
Take the optimal stage value as given: it is quadratic until full effort is reached
and linear afterwards. When two stages are required and second-stage effort is paid
only after a first success, apply the first stage's value function to the second's.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
unilateral returns. Contingent costs and the two-stage ordering are specified here. -/
def stage (c z : ℝ) := if z≤c then z ^ 2 / (2 * c) else z - c / 2

/-- **Putting the costly stage first has its greatest value at an interior prize.**
Take cost coefficients two and one in either order, with a nonnegative prize paid
only if both stages succeed. Putting the costly stage first is never worse; it is
strictly better exactly for prizes strictly between zero and $5/2$. The difference
in optimized value has a unique maximum. Its prize is between $3/2$ and two and
solves $t^3-4t+2=0$. Thus making the prize arbitrarily large eliminates rather than
magnifies the advantage from sequencing costs. There is no comparison here between
paying both effort costs in advance and conditioning the second cost on success.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The order comparison and its maximum are obtained here. -/
theorem premium :
    let G := fun z => stage 2 (stage 1 z) - stage 1 (stage 2 z)
    (∀ z ≥ 0, 0≤G z ∧ (0<G z ↔ 0<z ∧ z<5 / 2)) ∧
      ∃ t ∈ Set.Ioo (3 / 2 : ℝ) 2, t ^ 3 - 4 * t + 2=0 ∧ ∀ z≥0, G z≤G t ∧ (G z=G t ↔ z=t) := by
  intro G
  let M := fun z : ℝ => (z - 1 / 2) ^ 2 / 4 - z ^ 4 / 32
  have l1 z (h : z≤1) : stage 1 z=z ^ 2 / 2 := by simp [stage, h]
  have l2 z (h : z≤2) : stage 2 z=z ^ 2 / 4 := by norm_num [stage, h]
  have h1 z (h : 1≤z) : stage 1 z=z - 1 / 2 := by
    rcases h.eq_or_lt with rfl|lt
    · norm_num [stage]
    · simp [stage, not_le.mpr lt]
  have h2 z (h : 2≤z) : stage 2 z=z - 1 := by
    rcases h.eq_or_lt with rfl|lt
    · norm_num [stage]
    · norm_num [stage, not_le.mpr lt]
  have first z (l : 0≤z) (r : z≤1) : G z=z ^ 4 / 32 := by
    have sq := pow_le_pow_left₀ l r 2
    dsimp only [G]; rw [l1 z r, l2 z (by linarith), l2 _ (by nlinarith), l1 _ (by nlinarith)]; ring
  have mid z (l : 1≤z) (r : z≤2) : G z=M z := by
    have sq := pow_le_pow_left₀ (show 0≤z by linarith) r 2
    dsimp only [G]; rw [h1 z l, l2 z r, l2 _ (by linarith), l1 _ (by nlinarith)]; dsimp [M]; ring
  have third z (l : 2≤z) (r : z≤5 / 2) : G z=(z - 5 / 2) ^ 2 / 4 := by
    dsimp only [G]
    rw [h1 z (by linarith), h2 z l, l2 _ (by linarith), h1 _ (by linarith)]; ring
  have last z (l : 5 / 2≤z) : G z=0 := by
    dsimp only [G]
    rw [h1 z (by linarith), h2 z (by linarith), h2 _ (by linarith), h1 _ (by linarith)]
    ring
  have midPos z (l : 1≤z) (r : z≤2) : 0<M z := by
    have c : z ^ 2≤(8 / 3) * (z - 1 / 2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r), r]
    have sq := pow_le_pow_left₀ (sq_nonneg z) c 2
    dsimp [M]; nlinarith only [sq, sq_pos_of_pos (show 0<z - 1 / 2 by linarith)]
  have f : Continuous (fun z : ℝ => z ^ 3 - 4 * z + 2) := by fun_prop
  have root := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ)≤2) f.continuousOn
  obtain ⟨t, atT, eq⟩ := root (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  change t ^ 3 - 4 * t + 2=0 at eq
  have lt : 3 / 2<t ∧ t<2 := by
    constructor <;> by_contra no
    · have h : t=3 / 2 := le_antisymm (le_of_not_gt no) atT.1; rw [h] at eq; norm_num at eq
    · have h : t=2 := le_antisymm atT.2 (le_of_not_gt no); rw [h] at eq; norm_num at eq
  have gap z (l : 1≤z) (ne : z≠t) : M z<M t := by
    have pos := mul_nonneg (sub_nonneg.mpr l) (show 0≤t by linarith only [lt.1])
    have a : 0<z ^ 2 + 2 * z * t + 3 * t ^ 2 - 8 := by
      nlinarith only [sq_nonneg (z - 1), sq_nonneg (t - 3 / 2), pos, lt.1, l]
    have h : 32 * (M t - M z)=(z - t) ^ 2 * (z ^ 2 + 2 * z * t + 3 * t ^ 2 - 8) := by
      dsimp [M]; linear_combination (norm := ring_nf) 4 * (z - t) * eq
    nlinarith only [h, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) a]
  have mt : G t=M t := mid t (by linarith only [lt.1]) lt.2.le
  constructor
  · intro z nn; rcases lt_or_ge z 1 with l|l
    · rw [first z nn l.le]; refine ⟨by positivity, ?_⟩; by_cases zero : z=0
      · simp [zero]
      · have p := lt_of_le_of_ne nn (Ne.symm zero)
        exact ⟨fun _ => ⟨p, by linarith⟩, fun _ => by positivity⟩
    · rcases le_or_gt z 2 with r|r
      · rw [mid z l r]
        exact ⟨(midPos z l r).le, iff_of_true (midPos z l r) ⟨by linarith, by linarith⟩⟩
      · rcases lt_or_ge z (5 / 2) with u|u
        · rw [third z r.le u.le]; have p := sq_pos_of_ne_zero (sub_ne_zero.mpr u.ne)
          exact ⟨by positivity, iff_of_true (by positivity) ⟨by linarith, u⟩⟩
        · rw [last z u]; simp [not_lt.mpr u]
  · refine ⟨t, lt, eq, ?_⟩; intro z nn; by_cases same : z=t
    · simp [same]
    have better : G z<G t := by
      rw [mt]; rcases lt_or_ge z 1 with l|l
      · have q := gap 1 le_rfl (by linarith only [lt.1]); rw [first z nn l.le]; dsimp [M] at q ⊢
        nlinarith only [q, pow_le_pow_left₀ nn l.le 4]
      · rcases le_or_gt z 2 with r|r
        · rw [mid z l r]
          exact gap z l same
        · have q := gap 2 (by norm_num) lt.2.ne'; dsimp [M] at q ⊢
          rcases le_or_gt z (5 / 2) with u|u
          · rw [third z r.le u]
            nlinarith only [q, mul_nonneg (sub_nonneg.mpr r.le) (show 0≤3 - z by linarith)]
          · rw [last z u.le]; linarith only [q]
    exact ⟨better.le,⟨fun h => (better.ne h).elim, False.elim ∘ same⟩⟩

end MathlibExt.GameTheory.SerialPreparationPremium
