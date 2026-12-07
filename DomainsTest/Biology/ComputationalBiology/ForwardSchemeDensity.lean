/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ForwardSchemeDensity
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the lower bound on the density of forward schemes
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ForwardSchemeDensity

open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity

/-! ### The bound `forwardDensityBound` -/

/-- At `w = k = 1` the bound is `(3/2 + 0 + 1/2) / 2 = 1`. -/
theorem forwardDensityBound_one_one : forwardDensityBound 1 1 = 1 := by
  norm_num [forwardDensityBound]

/-- At `w = 2`, `k = 1` the floor `⌊-1/2⌋ = -1` is cut off by the maximum with `0`, and the
bound is `(3/2 + 1/4) / 3 = 7/12`. -/
theorem forwardDensityBound_two_one : forwardDensityBound 2 1 = 7 / 12 := by
  norm_num [forwardDensityBound]

/-- Without the maximum with `0`, the value at `w = 2`, `k = 1` would be
`(3/2 - 1 + 1/4) / 3 = 1/4`. -/
example : forwardDensityBound 2 1 ≠ 1 / 4 := by
  rw [forwardDensityBound_two_one]
  norm_num

/-- At `w = 2`, `k = 5` the floor `⌊3/2⌋ = 1` adds one, and the bound is
`(3/2 + 1 + 1/4) / 7 = 11/28`. -/
theorem forwardDensityBound_two_five : forwardDensityBound 2 5 = 11 / 28 := by
  norm_num [forwardDensityBound]

/-- Without the floor, the value at `w = 2`, `k = 5` would be `(3/2 + 3/2 + 1/4) / 7 = 13/28`,
and with a ceiling instead of the floor it would be `(3/2 + 2 + 1/4) / 7 = 15/28`. -/
example : forwardDensityBound 2 5 ≠ 13 / 28 ∧ forwardDensityBound 2 5 ≠ 15 / 28 := by
  rw [forwardDensityBound_two_five]
  norm_num

/-- At `w = 2`, `k = 4` the quotient `(k - w)/w = 1` is an integer, and the bound is
`(3/2 + 1 + 1/4) / 6 = 11/24`. -/
example : forwardDensityBound 2 4 = 11 / 24 := by
  norm_num [forwardDensityBound]

/-- At `w = 3`, `k = 4` the floor `⌊1/3⌋ = 0` adds nothing, and the bound is
`(3/2 + 1/6) / 7 = 5/21`. -/
example : forwardDensityBound 3 4 = 5 / 21 := by
  norm_num [forwardDensityBound]

/-- At `w = 0`, Lean's convention `x / 0 = 0` gives `(3/2) / k`; for `k = 2` this is `3/4`. -/
example : forwardDensityBound 0 2 = 3 / 4 := by
  norm_num [forwardDensityBound]

/-! ### Minimizers schemes -/

/-- The order on `1`-mers by the value of their letter. -/
noncomputable def ord1 : (Fin 1 → Fin 2) → ℝ := fun x => ((x 0 : ℕ) : ℝ)

/-- The order on `2`-mers read as binary numbers, first letter most significant. -/
noncomputable def ord2 : (Fin 2 → Fin 2) → ℝ := fun x => 2 * ((x 0 : ℕ) : ℝ) + ((x 1 : ℕ) : ℝ)

/-- The window `1 0` (`w = 2`, `k = 1`). -/
def win10 : Fin (2 + 1 - 1) → Fin 2 := fun i => if i.val = 0 then 1 else 0

/-- The window `0 0` (`w = 2`, `k = 1`). -/
def win00 : Fin (2 + 1 - 1) → Fin 2 := fun _ => 0

/-- The window `1 1 0` (`w = 2`, `k = 2`). -/
def win110 : Fin (2 + 2 - 1) → Fin 2 := fun i => if i.val = 2 then 0 else 1

/-- In `1 0` the smallest `1`-mer is the letter `0` at position `1`. -/
theorem minimizerScheme_win10 :
    (minimizerScheme (w := 2) (k := 1) (by norm_num) ord1 win10 : ℕ) = 1 := by
  refine minimizerPos_eq ord1 win10 1 (by norm_num) (fun z hz => ?_) (fun z hz hz1 => ?_)
  · have : z < 2 := by omega
    interval_cases z <;> simp [ord1, tmer, win10]
  · interval_cases z
    simp [ord1, tmer, win10]

/-- The scheme does not select the first `k`-mer of `1 0`, which is not the smallest. -/
example : (minimizerScheme (w := 2) (k := 1) (by norm_num) ord1 win10 : ℕ) ≠ 0 := by
  rw [minimizerScheme_win10]
  norm_num

/-- In `0 0` both `1`-mers tie and the leftmost one, at position `0`, is selected. -/
theorem minimizerScheme_win00 :
    (minimizerScheme (w := 2) (k := 1) (by norm_num) ord1 win00 : ℕ) = 0 :=
  minimizerPos_eq ord1 win00 0 (by norm_num) (fun z hz => by simp [ord1, tmer, win00])
    (fun z hz hz0 => absurd hz0 (Nat.not_lt_zero z))

/-- Ties are not broken to the right: the scheme does not select position `1` of `0 0`. -/
example : (minimizerScheme (w := 2) (k := 1) (by norm_num) ord1 win00 : ℕ) ≠ 1 := by
  rw [minimizerScheme_win00]
  norm_num

/-- In `1 1 0` with `k = 2` the `2`-mers are `1 1` (value `3`) and `1 0` (value `2`), so the
`2`-mer at position `1` is selected. -/
theorem minimizerScheme_win110 :
    (minimizerScheme (w := 2) (k := 2) (by norm_num) ord2 win110 : ℕ) = 1 := by
  refine minimizerPos_eq ord2 win110 1 (by norm_num) (fun z hz => ?_) (fun z hz hz1 => ?_)
  · have : z < 2 := by omega
    interval_cases z <;> simp [ord2, tmer, win110]
  · interval_cases z
    simp [ord2, tmer, win110]

/-- The first `2`-mer of `1 1 0` is not selected. -/
example : (minimizerScheme (w := 2) (k := 2) (by norm_num) ord2 win110 : ℕ) ≠ 0 := by
  rw [minimizerScheme_win110]
  norm_num

example : minimizerScheme (w := 2) (k := 1) (by norm_num) ord1 =
    modMinimizer (k := 1) (by norm_num : 0 < 2) ord1 :=
  minimizerScheme_eq_modMinimizer _ ord1

example : IsForward (minimizerScheme (w := 2) (k := 2) (by norm_num) ord2) :=
  isForward_minimizerScheme _ ord2

/-! ### The lower bound on concrete schemes -/

/-- The scheme that always selects the first `k`-mer, for `w = 2`, `k = 1`. -/
def first21 : (Fin (2 + 1 - 1) → Fin 2) → Fin 2 := fun _ => 0

theorem isForward_first21 : IsForward first21 := fun c => by simp [first21]

/-- The charged-context probability of `first21` is at least `7/12`. -/
example : (7 / 12 : ℝ) ≤ uniformProb (2 + 1) (Charged first21) := by
  rw [← forwardDensityBound_two_one]
  exact forwardDensityBound_le_uniformProb_charged le_rfl isForward_first21

/-- With `w = 1` every context is charged, so the unique scheme for `w = k = 1` has
charged-context probability `1`, equal to the bound `forwardDensityBound 1 1`. -/
example (g : (Fin (1 + 1 - 1) → Fin 2) → Fin 1) :
    uniformProb (1 + 1) (Charged g) = 1 ∧
      forwardDensityBound 1 1 ≤ uniformProb (1 + 1) (Charged g) := by
  have hfwd : IsForward g := fun c => by simp
  have hall : ∀ c, Charged g c := fun c => by simp [Charged]
  refine ⟨?_, forwardDensityBound_le_uniformProb_charged le_rfl hfwd⟩
  rw [uniformProb, Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- Every density of `first21` is at least `7/12`. -/
example (d : ℝ) (hd : HasDensity first21 d) : (7 / 12 : ℝ) ≤ d := by
  rw [← forwardDensityBound_two_one]
  exact forwardDensityBound_le_of_hasDensity le_rfl isForward_first21 hd

/-- For `k = 1` and `ε = 1/2`, forward schemes with large windows have density factor at
least `1`. -/
example : ∀ᶠ w in Filter.atTop, ∀ f : (Fin (w + 1 - 1) → Fin 2) → Fin w, IsForward f →
    ∀ d : ℝ, HasDensity f d → 3 / 2 - 1 / 2 ≤ d * (w + 1) :=
  eventually_three_halves_sub_le_densityFactor le_rfl (by norm_num)

end DomainsTest.Biology.ComputationalBiology.ForwardSchemeDensity
