/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The break-even price of a finite signal

An observer chooses an action from a finite nonempty set `D`; the loss of action `a` in state
`s` of a finite set `S` is `L s a`, and `w s y` is the weight of state `s` together with signal
`y` of a finite set `Y`. Write `h y a = ∑ s, w s y * L s a`. The observer either commits to an
action `a` without the signal, at loss `∑ y, h y a`, or pays a fee `c` once and then follows a
policy `π : Y → D`, at loss `c + ∑ y, h y (π y)`. The gross saving of the signal is

  `V = min_a ∑ y, h y a - ∑ y, min_a h y a`,

the unnormalized value of imperfect information `evii` for the utility `-L`.

## Main results

* `break_even_price`: `V` is that value of information and is nonnegative; some plan that buys
  the signal has the least loss among all plans exactly when `c ≤ V`, and some plan that skips
  it does exactly when `V ≤ c`; at `c = V` both do.

## Implementation notes

The weights and the fee are arbitrary real numbers: the statement needs neither nonnegative
weights, nor total weight one, nor `c ≥ 0`. In the proof, a best policy picks a minimizer of
`h y` for every signal `y`; it attains `∑ y, min_a h y a`, and no policy does better.
`evii_neg_eq` (undocumented) writes `evii` for the utility `-L` as `V`.

## References

* D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational Agents*,
  2nd ed., Cambridge University Press (2017), numbering of the authors' online edition: §9.4.
-/

@[expose] public section

open Finset

namespace MathlibExt.Probability.Decision.BreakEvenPrice

open MathlibExt.Probability.Decision.ValueOfInformation

variable {S Y D : Type*} [Fintype S] [Fintype Y] [Fintype D] [Nonempty D]

-- A policy that picks a minimizer in every column attains the sum of the column minima.
private theorem exists_sum_eq_sum_inf' (h : Y → D → ℝ) :
    ∃ π : Y → D, ∑ y, h y (π y) = ∑ y, univ.inf' univ_nonempty (h y) := by
  choose π hπ using fun y => exists_mem_eq_inf' (univ_nonempty (α := D)) (h y)
  exact ⟨π, sum_congr rfl fun y _ => (hπ y).2.symm⟩

-- No policy does better than the sum of the column minima.
private theorem sum_inf'_le_sum (h : Y → D → ℝ) (π : Y → D) :
    ∑ y, univ.inf' univ_nonempty (h y) ≤ ∑ y, h y (π y) :=
  sum_le_sum fun y _ => inf'_le (h y) (mem_univ _)

-- The largest value of `-f` over the actions is minus the least value of `f`.
private theorem sup'_neg (f : D → ℝ) :
    univ.sup' univ_nonempty (fun a => -f a) = -univ.inf' univ_nonempty f := by
  apply le_antisymm
  · exact sup'_le _ _ fun a ha => neg_le_neg (inf'_le f ha)
  · obtain ⟨a, ha, hfa⟩ := exists_mem_eq_inf' (univ_nonempty (α := D)) f
    rw [hfa]
    exact le_sup' (fun a => -f a) ha

theorem evii_neg_eq (w : S → Y → ℝ) (L : S → D → ℝ) :
    evii univ univ_nonempty w (fun a s => -L s a) =
      (univ.inf' univ_nonempty fun a => ∑ y, ∑ s, w s y * L s a) -
        ∑ y, univ.inf' univ_nonempty fun a => ∑ s, w s y * L s a := by
  have hcol (y : Y) (a : D) : ∑ s, w s y * -L s a = -∑ s, w s y * L s a := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun s _ => mul_neg _ _
  have hfix (a : D) : commitValue w (fun a s => -L s a) a = -∑ y, ∑ s, w s y * L s a := by
    rw [commitValue, sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun y _ => hcol y a
  simp only [evii, informedValue, hcol, hfix, sup'_neg, sum_neg_distrib]
  ring

/-- **The break-even price of a finite signal.** Let `S`, `Y` and `D` be finite sets of states,
signals and actions, `D` nonempty; let `w s y` be real weights of the pairs of a state and a
signal, `L s a` real losses and `c` a real fee, and write `h_y(a) = ∑_s w s y L(s, a)`. Without
the signal the observer commits to an action `a`, at loss `∑_y h_y(a)`. With it the observer
pays `c` once and follows any policy `π : Y → D`, at loss `c + ∑_y h_y(π(y))`. Let
`V = min_a ∑_y h_y(a) - ∑_y min_a h_y(a)` be the gross saving. Then `V` is `evii`, the
unnormalized value of imperfect information, for the utility `-L`, and `V ≥ 0`. Some plan that
buys the signal has the least loss among all plans exactly when `c ≤ V`, and some plan that
skips the signal has the least loss among all plans exactly when `V ≤ c`. At `c = V` both
acquisition choices are optimal: some plan that buys and some plan that skips both have the
least loss.

The source's version: for a random variable `X` and a decision `D` in a no-forgetting decision
network `N`, the value of information about `X` for `D` is the value of `N` with an arc added
from `X` to `D` (and the no-forgetting arcs from `X` to the later decisions) minus the value of
`N` without them, "only defined when `X` is not a successor of `D`"; Poole and Mackworth state
that it "is never negative" and that it "is a bound on the amount the agent should be willing to
pay (in terms of loss of utility) for information".

Source: D. L. Poole and A. K. Mackworth, *Artificial Intelligence: Foundations of Computational
Agents*, 2nd ed., Cambridge University Press (2017), numbering of the authors' online edition
(the version read): §9.4, the definition of the value of information just before Example 9.23
and its properties after that example. The two equivalences and the case of equality are
derived here. -/
theorem break_even_price (w : S → Y → ℝ) (L : S → D → ℝ) (c : ℝ) :
    let h : Y → D → ℝ := fun y a => ∑ s, w s y * L s a
    let V : ℝ := (univ.inf' univ_nonempty fun a => ∑ y, h y a) -
      ∑ y, univ.inf' univ_nonempty (h y)
    (V = evii univ univ_nonempty w (fun a s => -L s a) ∧ 0 ≤ V) ∧
      ((∃ π : Y → D, (∀ π' : Y → D, c + ∑ y, h y (π y) ≤ c + ∑ y, h y (π' y)) ∧
          ∀ a, c + ∑ y, h y (π y) ≤ ∑ y, h y a) ↔ c ≤ V) ∧
      ((∃ a : D, (∀ a', ∑ y, h y a ≤ ∑ y, h y a') ∧
          ∀ π : Y → D, ∑ y, h y a ≤ c + ∑ y, h y (π y)) ↔ V ≤ c) ∧
      (c = V → (∃ π : Y → D, (∀ π' : Y → D, c + ∑ y, h y (π y) ≤ c + ∑ y, h y (π' y)) ∧
          ∀ a, c + ∑ y, h y (π y) ≤ ∑ y, h y a) ∧
        ∃ a : D, (∀ a', ∑ y, h y a ≤ ∑ y, h y a') ∧
          ∀ π : Y → D, ∑ y, h y a ≤ c + ∑ y, h y (π y)) := by
  intro h V
  have hV : V = evii univ univ_nonempty w (fun a s => -L s a) := (evii_neg_eq w L).symm
  obtain ⟨π₀, hπ₀⟩ := exists_sum_eq_sum_inf' h
  obtain ⟨a₀, -, ha₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := D)) fun a => ∑ y, h y a
  have hmin (π : Y → D) := sum_inf'_le_sum h π
  have hfix (a : D) : univ.inf' univ_nonempty (fun a => ∑ y, h y a) ≤ ∑ y, h y a :=
    inf'_le _ (mem_univ a)
  have hbuy : (∃ π : Y → D, (∀ π' : Y → D, c + ∑ y, h y (π y) ≤ c + ∑ y, h y (π' y)) ∧
      ∀ a, c + ∑ y, h y (π y) ≤ ∑ y, h y a) ↔ c ≤ V := by
    constructor
    · rintro ⟨π, -, hπ⟩
      have := hπ a₀
      have := hmin π
      simp only [V]
      linarith
    · intro hc
      refine ⟨π₀, fun π' => ?_, fun a => ?_⟩
      · rw [hπ₀]
        linarith [hmin π']
      · rw [hπ₀]
        simp only [V] at hc
        linarith [hfix a]
  have hskip : (∃ a : D, (∀ a', ∑ y, h y a ≤ ∑ y, h y a') ∧
      ∀ π : Y → D, ∑ y, h y a ≤ c + ∑ y, h y (π y)) ↔ V ≤ c := by
    constructor
    · rintro ⟨a, -, ha⟩
      have := ha π₀
      have := hfix a
      simp only [V]
      linarith
    · intro hc
      refine ⟨a₀, fun a' => ?_, fun π => ?_⟩
      · rw [← ha₀]
        exact hfix a'
      · rw [← ha₀]
        simp only [V] at hc
        linarith [hmin π]
  exact ⟨⟨hV, hV ▸ evii_nonneg⟩, hbuy, hskip, fun hcV => ⟨hbuy.2 hcV.le, hskip.2 hcV.ge⟩⟩

end MathlibExt.Probability.Decision.BreakEvenPrice
