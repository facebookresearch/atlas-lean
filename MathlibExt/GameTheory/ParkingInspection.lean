/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.ParkingInspection

open Convexity LemkeHowsonWanted TwoByTwo

/-- **Driver's inspection-game payoff.** The row player's actions are legal parking (row $0$)
and illegal parking (row $1$); the column player's actions are skipping the check (column $0$)
and inspecting (column $1$). Parking legally pays zero. A driver who parks illegally gains
$g$ without a check and receives $-f$ with a check.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.4, pp. 76–77, for the numerical payoff table; its two payoff
parameters are introduced here. -/
def driver (g f : ℝ) : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![g, -f]]

/-- **Inspector's payoff.** If the driver parks legally (row $0$), skipping a check pays
zero and checking costs $c$. Illegal parking (row $1$) costs the inspector $d$ if unchecked
and $b$ if checked. The columns are no check first, then check.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.4, pp. 76–77, for the numerical payoff table; the three-parameter
form is used here. -/
def inspector (c d b : ℝ) : Fin 2 → Fin 2 → ℝ := ![![0, -c], ![-d, -b]]

/-- **Inspection incentives determine both mixing probabilities.** In the two-action parking
game, illegal parking gains $g>0$ when unchecked and loses $f>0$ when checked, while legal
parking pays zero. The inspector pays $c>0$ to check a legal driver and loses $d$ or $b$ for
an unchecked or checked violation, with $d>b$. For any independent lotteries $x,y$, neither
player can improve by changing its own lottery exactly when the probability of legal parking
is $(d-b)/(c+d-b)$ and that of skipping inspection is $f/(f+g)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.4, pp. 76–77, for the numerical equilibrium. The parameterized
characterization is proved here. -/
theorem equilibrium_iff {g f c d b : ℝ} (hg : 0 < g) (hf : 0 < f) (hc : 0 < c) (hd : b < d)
    (x y : StdSimplex ℝ (Fin 2)) : IsBimatrixNash (driver g f) (inspector c d b) x y ↔
    x.weights 0 = (d-b)/(c+(d-b)) ∧ y.weights 0 = f/(f+g) := by
  have A : rowGap (driver g f) 0 = -g := by simp [rowGap, driver]
  have B : rowGap (driver g f) 1 = f := by simp [rowGap, driver]
  have C : colGap (inspector c d b) 0 = c := by simp [colGap, inspector]
  have D : colGap (inspector c d b) 1 = -(d-b) := by simp [colGap, inspector]; ring
  rw [isBimatrixNash_iff_of_crossing (driver g f) (inspector c d b) x y
    (by rw [A,B]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hg) hf)
    (by rw [C,D]; exact mul_neg_of_pos_of_neg hc (neg_neg_of_pos (sub_pos.mpr hd)))]
  simp only [A,B,C,D,not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) hc.le),
    false_and, or_false, sub_neg_eq_add]
  have he : -(d-b)-c = -(c+(d-b)) := by ring
  rw [he, neg_div_neg_eq]

private theorem payoff_forms (g f c d b : ℝ) (x y : StdSimplex ℝ (Fin 2)) :
    bilinPayoff (driver g f) x y = (1 - x.weights 0) * ((g+f)*y.weights 0-f) ∧
    bilinPayoff (inspector c d b) x y = -(x.weights 0 * c * (1-y.weights 0)) -
      (1-x.weights 0)*(d*y.weights 0+b*(1-y.weights 0)) := by
  have hx : x.weights 1 = 1-x.weights 0 := by linarith [x.total_fin_two]
  have hy : y.weights 1 = 1-y.weights 0 := by linarith [y.total_fin_two]
  simp [bilinPayoff, Fin.sum_univ_two, driver, inspector, hx, hy]; constructor <;> ring

/-- **Equilibrium versus safety in the numerical parking game.** The driver's payoffs for
legal parking are zero; the two illegal-parking payoffs, without and with inspection, are
$10,-90$. The inspector's payoffs in those column orders are $(0,-1)$ and $(-10,-6)$ in the
legal and illegal rows. Equilibrium means neither player gains by changing its mixed strategy:
it requires legal parking with probability $4/5$ and inspection with probability $1/10$.
The expected payoffs are then $0,-2$. In contrast, parking legally guarantees zero against
any inspection policy, and inspecting guarantees at least $-6$ against any driver. These two
pure safety choices do not form an equilibrium.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.4, pp. 76–77. -/
theorem parking_equilibrium_and_safety (x y : StdSimplex ℝ (Fin 2)) :
    (IsBimatrixNash (driver 10 90) (inspector 1 10 6) x y ↔
      x.weights 0 = 4/5 ∧ y.weights 1 = 1/10) ∧
    (IsBimatrixNash (driver 10 90) (inspector 1 10 6) x y →
      bilinPayoff (driver 10 90) x y = 0 ∧ bilinPayoff (inspector 1 10 6) x y = -2) ∧
    bilinPayoff (driver 10 90) (StdSimplex.single 0) y = 0 ∧
    -6 ≤ bilinPayoff (inspector 1 10 6) x (StdSimplex.single 1) ∧
    ¬ IsBimatrixNash (driver 10 90) (inspector 1 10 6)
      (StdSimplex.single 0) (StdSimplex.single 1) := by
  have H := equilibrium_iff (g := 10) (f := 90) (c := 1) (d := 10) (b := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y
  norm_num at H
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [H]; constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,by linarith [y.total_fin_two]⟩
  · intro h; obtain ⟨hx,hy⟩ := H.mp h
    obtain ⟨e₁,e₂⟩ := payoff_forms 10 90 1 10 6 x y; rw [e₁,e₂,hx,hy]; norm_num
  · rw [(payoff_forms 10 90 1 10 6 _ y).1]; simp [StdSimplex.weights_single]
  · rw [(payoff_forms 10 90 1 10 6 x _).2]
    norm_num [StdSimplex.weights_single, Finsupp.single_apply]
    linarith [x.weights_nonneg 0]
  · rw [equilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [StdSimplex.weights_single]

/-- **Sharp safety levels in the numerical inspection game.** With driver's rows $(0,0)$,
$(10,-90)$ and inspector's rows $(0,-1)$, $(-10,-6)$, let $x,y$ be arbitrary mixed
strategies. The driver's expected payoff is at least zero against every inspection policy
exactly when the driver parks legally for certain. The inspector guarantees at least $-6$
against every parking policy exactly when the inspector always checks.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.1.4, pp. 76–77, for the safety choices. Their uniqueness among
arbitrary lotteries is proved here. -/
theorem guarantees_iff (x y : StdSimplex ℝ (Fin 2)) :
    ((∀ y', 0 ≤ bilinPayoff (driver 10 90) x y') ↔ x.weights 0 = 1) ∧
    ((∀ x', -6 ≤ bilinPayoff (inspector 1 10 6) x' y) ↔ y.weights 0 = 0) := by
  constructor <;> constructor
  · intro h; have bad := h (StdSimplex.single 1)
    rw [(payoff_forms 10 90 1 10 6 x _).1] at bad
    norm_num [StdSimplex.weights_single, Finsupp.single_apply] at bad
    linarith [x.weights_apply_le_one 0]
  · intro hx y'; rw [(payoff_forms 10 90 1 10 6 x y').1, hx]; norm_num
  · intro h; have bad := h (StdSimplex.single 1)
    rw [(payoff_forms 10 90 1 10 6 _ y).2] at bad
    norm_num [StdSimplex.weights_single, Finsupp.single_apply] at bad
    linarith [y.weights_nonneg 0]
  · intro hy x'; rw [(payoff_forms 10 90 1 10 6 x' y).2, hy]; linarith [x'.weights_nonneg 0]

end MathlibExt.GameTheory.ParkingInspection
