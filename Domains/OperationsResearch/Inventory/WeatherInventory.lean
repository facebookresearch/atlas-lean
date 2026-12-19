/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Optimal inventory under two weather outcomes

An order can leave some of the cash budget unused. Profit is sales revenue less the actual
purchase cost, so no special assumption of full investment is needed. Weather is drawn with
a specified probability rather than selected by a minimizing player.
-/

@[expose] public noncomputable section

namespace Inventory.WeatherInventory

/-- **Realised profit of an order in each weather.** An order of `u` umbrellas and `g` pairs of
sunglasses (nonnegative whole numbers) is placed once, before the weather is observed; its
realised profit depends on the weather (`rain = true` for rain). An umbrella costs 5 and sells for
10; a pair of sunglasses costs 2 and sells for 5. Rain demand is 500 umbrellas and no glasses;
sunshine demand is 100 umbrellas and 1000 pairs of glasses. Sales of each good are capped by its
demand and excess units have no salvage value, so the profit is the revenue from these sales minus
the cost `5 * u + 2 * g` of the whole order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, specifies the prices and weather demands
and presents two buying strategies. Here the same payoffs are defined for arbitrary whole-unit
orders, with sales capped separately for each good. -/
def profit (rain : Bool) (u g : ℕ) : ℤ :=
  (if rain then 10 * (min u 500 : ℕ) else 10 * min u 100 + 5 * min g 1000 : ℕ) -
    (5 * (u : ℤ) + 2 * g)

/-- **Expected concession profit at a prescribed rain probability.** With rain chance $p$ in
$[0,1]$, the expected profit from an order is its rain profit weighted by $p$ plus its sunshine
profit weighted by $1-p$. The formula extends algebraically to a real argument; only probabilities
in $[0,1]$ are used in the optimality statements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks for optimal play at rain chance
one half. The general-probability expectation for the enlarged inventory menu is defined here. -/
def expected (p : ℝ) (stock : ℕ × ℕ) : ℝ :=
  p * profit true stock.1 stock.2 + (1 - p) * profit false stock.1 stock.2

private theorem cap_rain {u g : ℕ} (budget : 5 * u + 2 * g ≤ 2500) :
    profit true u g ≤ 2500 ∧ (profit true u g = 2500 ↔ u = 500 ∧ g = 0) := by
  simp only [profit, ↓reduceIte]; push_cast; omega

private theorem cap_sun (u g : ℕ) : profit false u g ≤ 3500 ∧
    (profit false u g = 3500 ↔ u = 100 ∧ g = 1000) := by
  simp only [profit, Bool.false_eq_true, ↓reduceIte]; push_cast; omega

private theorem cap_break {u g : ℕ} (budget : 5 * u + 2 * g ≤ 2500) :
    5 * profit true u g + 4 * profit false u g ≤ 6500 ∧
    (5 * profit true u g + 4 * profit false u g = 6500 ↔
      ∃ k : ℕ, k ≤ 200 ∧ u = 100 + 2 * k ∧ g + 5 * k = 1000) := by
  have core : 5 * profit true u g + 4 * profit false u g ≤ 6500 ∧
      (5 * profit true u g + 4 * profit false u g = 6500 ↔ 5 * u + 2 * g = 2500 ∧ 100 ≤ u) := by
    have hu : u ≤ 500 := by omega
    by_cases uu : u ≤ 100 <;> by_cases gg : g ≤ 1000 <;>
      simp only [profit, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hu,
        Nat.min_def, uu, gg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> omega
  refine ⟨core.1, core.2.trans ?_⟩; constructor
  · rintro ⟨full, lower⟩; exact ⟨(u - 100) / 2, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, hu, hg⟩; omega

private theorem sunny_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p < 5 / 9) {u g : ℕ}
    (budget : 5 * u + 2 * g ≤ 2500) : expected p (u, g) ≤ 3500 - 5000 * p ∧
      (expected p (u, g) = 3500 - 5000 * p ↔ u = 100 ∧ g = 1000) := by
  let S : ℝ := profit false u g; let R : ℝ := profit true u g
  have hs : S ≤ 3500 := by dsimp [S]; exact_mod_cast (cap_sun u g).1
  have hb : 5 * R + 4 * S ≤ 6500 := by dsimp [S, R]; exact_mod_cast (cap_break budget).1
  have frac : 0 < 5 - 9 * p := by linarith
  have id : 5 * (3500 - 5000 * p - expected p (u, g)) =
      (5 - 9 * p) * (3500 - S) + p * (6500 - (5 * R + 4 * S)) := by
    dsimp [expected, R, S]; ring
  have nz := mul_nonneg hp (sub_nonneg.mpr hb)
  refine ⟨by nlinarith [mul_nonneg frac.le (sub_nonneg.mpr hs)], ?_⟩
  constructor
  · intro eq; apply (cap_sun u g).2.mp; suffices S = 3500 by dsimp [S] at this; exact_mod_cast this
    apply le_antisymm hs; by_contra! strict
    nlinarith [mul_pos frac (sub_pos.mpr strict)]
  · rintro ⟨rfl, rfl⟩; norm_num [expected, profit]; ring

private theorem rainy_bound {p : ℝ} (hp : 5 / 9 < p) (hp' : p ≤ 1) {u g : ℕ}
    (budget : 5 * u + 2 * g ≤ 2500) : expected p (u, g) ≤ 4000 * p - 1500 ∧
      (expected p (u, g) = 4000 * p - 1500 ↔ u = 500 ∧ g = 0) := by
  let S : ℝ := profit false u g; let R : ℝ := profit true u g
  have hr : R ≤ 2500 := by dsimp [R]; exact_mod_cast (cap_rain budget).1
  have hb : 5 * R + 4 * S ≤ 6500 := by dsimp [S, R]; exact_mod_cast (cap_break budget).1
  have frac : 0 < 9 * p - 5 := by linarith
  have id : 4 * (4000 * p - 1500 - expected p (u, g)) =
      (9 * p - 5) * (2500 - R) + (1 - p) * (6500 - (5 * R + 4 * S)) := by
    dsimp [expected, R, S]; ring
  have nz := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hb)
  refine ⟨by nlinarith [mul_nonneg frac.le (sub_nonneg.mpr hr)], ?_⟩
  constructor
  · intro eq; apply (cap_rain budget).2.mp
    suffices R = 2500 by dsimp [R] at this; exact_mod_cast this
    apply le_antisymm hr; by_contra! strict
    nlinarith [mul_pos frac (sub_pos.mpr strict)]
  · rintro ⟨rfl, rfl⟩; norm_num [expected, profit]; ring

/-- **Best two-state inventory orders, including the exact indifference boundary.** With a
2500 budget, an umbrella costs 5 and sells for 10, and sunglasses cost 2 and sell for 5.
Rain demand is $(500,0)$ and sunshine demand $(100,1000)$; excess stock has no salvage value.
For integer purchasing let $p\in[0,1]$ be the rain probability.
Below $5/9$ the unique best order is 100 umbrellas and 1000 glasses;
above $5/9$ it is 500 umbrellas alone. At exactly $5/9$, all and only the orders
$(100+2k,1000-5k)$ for integers $0\le k\le200$ maximize expected profit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks which of the rain and sunshine
plans to use with equal chances. The extension to arbitrary rain probabilities, all affordable
integer stocks including unspent budgets, and the exact boundary orders are proved here. -/
theorem optimal_orders {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (u g : ℕ)
    (budget : 5 * u + 2 * g ≤ 2500) :
    IsMaxOn (expected p) {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} (u, g) ↔
      (if p < 5 / 9 then u = 100 ∧ g = 1000 else if 5 / 9 < p then u = 500 ∧ g = 0
       else ∃ k : ℕ, k ≤ 200 ∧ u = 100 + 2 * k ∧ g + 5 * k = 1000) := by
  have sun : expected p (100, 1000) = 3500 - 5000 * p := by norm_num [expected, profit]; ring
  have rain : expected p (500, 0) = 4000 * p - 1500 := by norm_num [expected, profit]; ring
  have memS : (100, 1000) ∈ {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} := by decide
  have memR : (500, 0) ∈ {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} := by decide
  by_cases lo : p < 5 / 9
  · rw [ite_eq_left lo]; constructor
    · intro H; apply (sunny_bound hp.1 lo budget).2.mp
      exact (sunny_bound hp.1 lo budget).1.antisymm (sun ▸ H memS)
    · intro eq z hz; rw [(sunny_bound hp.1 lo budget).2.mpr eq]
      exact (sunny_bound hp.1 lo hz).1
  · rw [ite_eq_right lo]; by_cases hi : 5 / 9 < p
    · rw [ite_eq_left hi]; constructor
      · intro H; apply (rainy_bound hi hp.2 budget).2.mp
        exact (rainy_bound hi hp.2 budget).1.antisymm (rain ▸ H memR)
      · intro eq z hz; rw [(rainy_bound hi hp.2 budget).2.mpr eq]
        exact (rainy_bound hi hp.2 hz).1
    · rw [ite_eq_right hi]; have he : p = 5 / 9 := by linarith
      subst p
      have id (a b : ℕ) : 9 * expected (5 / 9) (a, b) =
          (5 * profit true a b + 4 * profit false a b : ℤ) := by
        push_cast; unfold expected; dsimp only; ring
      have upper {a b : ℕ} (h : 5 * a + 2 * b ≤ 2500) : expected (5 / 9) (a, b) ≤ 6500 / 9 := by
        have z : ((5 * profit true a b + 4 * profit false a b : ℤ) : ℝ) ≤ 6500 := by
          exact_mod_cast (cap_break h).1
        linarith [id a b]
      constructor
      · intro H; apply (cap_break budget).2.mp
        have lower : expected (5 / 9) (100, 1000) ≤ expected (5 / 9) (u, g) := H memS
        rw [sun] at lower
        have z : ((5 * profit true u g + 4 * profit false u g : ℤ) : ℝ) = 6500 := by
          linarith [id u g, upper budget]
        exact_mod_cast z
      · intro eq z hz; have eq' := (cap_break budget).2.mpr eq
        have zz : ((5 * profit true u g + 4 * profit false u g : ℤ) : ℝ) = 6500 := by
          exact_mod_cast eq'
        change expected (5 / 9) (z.1, z.2) ≤ expected (5 / 9) (u, g)
        have := upper hz; linarith [id u g]

/-- **The sunshine inventory uniquely maximizes profit at equal rain and sunshine odds.**
With a 2500 budget, umbrellas bought for 5 and sold for 10, sunglasses bought for 2 and sold for
5, and no salvage, demands are $(500,0)$ in rain and $(100,1000)$ in sunshine. At rain chance
$1/2$, the sunshine order earns expected profit 1000; the rain order earns 500. Choosing
the rain order with probability $q\in[0,1]$ and the sunshine order otherwise, independently of
the weather, gives expected profit $1000-500q$, which is $500q$ less than the sunshine order.
No other affordable whole-unit order ties the sunshine order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.13, p. 52, asks for the optimal strategy among
two weather plans at rain probability one half. The exact net profits and uniqueness among
all affordable whole-unit orders are proved here. -/
theorem fair_weather (u g : ℕ) (budget : 5 * u + 2 * g ≤ 2500) :
    expected (1 / 2) (100, 1000) = 1000 ∧ expected (1 / 2) (500, 0) = 500 ∧
      (IsMaxOn (expected (1 / 2)) {z : ℕ × ℕ | 5 * z.1 + 2 * z.2 ≤ 2500} (u, g) ↔
        u = 100 ∧ g = 1000) ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
        q * expected (1 / 2) (500, 0) + (1 - q) * expected (1 / 2) (100, 1000) =
          1000 - 500 * q := by
  have h₁ : expected (1 / 2) (100, 1000) = 1000 := by norm_num [expected, profit]
  have h₂ : expected (1 / 2) (500, 0) = 500 := by norm_num [expected, profit]
  refine ⟨h₁, h₂, ?_, fun q _ => ?_⟩
  · simpa only [show (1 / 2 : ℝ) < 5 / 9 by norm_num, ↓reduceIte] using
      optimal_orders (p := 1 / 2) (by constructor <;> norm_num) u g budget
  · rw [h₁, h₂]; ring

end Inventory.WeatherInventory
