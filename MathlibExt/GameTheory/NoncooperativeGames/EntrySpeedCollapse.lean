/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A vanishing service improvement can sharply reduce equilibrium surplus -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EntrySpeedCollapse

/-- **Net surplus of an entrant when service is shared.** Each of two potential users
may stay away for zero, or obtain a unit benefit and pay the congestion delay. At speed
$s>0$ delay is the number who enter divided by $s$. The first Boolean is the user's
action and the second is the other user's action; true means entering.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, uses load-dependent
latency. The entry choice and speed-indexed surplus are defined here. -/
def utility (s : ℝ) (enter other : Bool) :=
  if enter then 1 - (if other then 2 else 1) / s else 0

/-- **A tiny speed gain can reduce total equilibrium surplus by any prescribed factor.**
For every factor $K>0$ and tolerance $t>0$ there are positive speeds $a<b$ less than
$t$ apart. At *every fixed positive load* delay is strictly shorter at $b$. Yet at $a$
precisely the two one-entrant profiles are pure equilibria, whereas at $b$ both enter
in the unique equilibrium. Its total net surplus is positive and less than $1/K$ times
the surplus at either old equilibrium. Equilibria test both possible unilateral
actions, so the comparison does not depend on an equilibrium-selection convention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, describes congestion
costs. The uniform loss-factor construction with endogenous entry is proved here. -/
theorem collapse (K t : ℝ) (factor : 0 < K) (tol : 0 < t) :
    let eq := fun s x y => (∀ z, utility s z y ≤ utility s x y) ∧
      ∀ z, utility s z x ≤ utility s y x
    let W := fun s x y => utility s x y + utility s y x
    ∃ a b : ℝ, 0<a ∧ a<b ∧ b - a<t ∧ (∀ n : ℝ, 0<n → n / b<n / a) ∧
      (∀ x y, eq a x y ↔ x≠y) ∧ (∀ x y, eq b x y ↔ x=true ∧ y=true) ∧
      0<W b true true ∧ ∀ x y, eq a x y → K * W b true true < W a x y := by
  intro eq W
  let e := min (t / 4) (min (1 / 4) (1 / (8 * (K + 1))))
  have ep : 0<e := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have et : e ≤ t / 4 := min_le_left ..
  have eqtr : e ≤ 1 / 4 := (min_le_right ..).trans (min_le_left ..)
  have ek : e ≤ 1 / (8 * (K + 1)) := (min_le_right ..).trans (min_le_right ..)
  let a := 2 - e; let b := 2 + e
  have a0 : 0<a := by dsimp [a]; linarith
  have a1 : 1<a := by dsimp [a]; linarith
  have a2 : a<2 := by dsimp [a]; linarith
  have b2 : 2<b := by dsimp [b]; linarith
  have b0 : 0<b := by linarith
  have gap : b - a<t := by dsimp [a, b]; linarith only [et, tol]
  have solo : 0<1 - 1 / a := sub_pos.mpr ((div_lt_one a0).2 a1)
  have bad : 1 - 2 / a<0 := sub_neg.mpr ((one_lt_div a0).2 a2)
  have good : 0<1 - 2 / b := sub_pos.mpr ((div_lt_one b0).2 b2)
  have solo' : 0<1 - 1 / b := sub_pos.mpr ((div_lt_one b0).2 (by linarith))
  have lower : 1 / 3<1 - 1 / a := by
    have z : 1 / a<2 / 3 := (div_lt_iff₀ a0).2 (by dsimp [a]; linarith); linarith only [z]
  have oneNew : 1 - 2 / b=e / b := by apply (eq_div_iff b0.ne').2; field_simp; dsimp [b]; ring
  have ceil : 2 * (e / b) ≤ e := by
    rw [← mul_div_assoc, div_le_iff₀ b0]; nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr b2.le)]
  have ke : K * e<1 / 3 := by
    have bound := (le_div_iff₀ (show 0<8 * (K + 1) by positivity)).1 ek
    nlinarith only [bound, ep]
  have old x y : eq a x y ↔ x≠y := by
    cases x <;> cases y <;> simp [eq, utility, Bool.forall_bool] <;> grind
  have new' x y : eq b x y ↔ x=true ∧ y=true := by
    cases x <;> cases y <;> simp [eq, utility, Bool.forall_bool] <;> grind
  refine ⟨a, b, a0, by linarith, gap, fun n hn => (div_lt_div_iff_of_pos_left hn b0 a0).2
    (by linarith), old, new', ?_, ?_⟩
  · dsimp [W, utility]; linarith only [good]
  · intro x y stable; have ne := (old _ _).1 stable
    have bound := mul_le_mul_of_nonneg_left ceil factor.le
    cases x <;> cases y <;> first | exact (ne rfl).elim |
      dsimp [W, utility]; rw [oneNew]; linarith only [lower, ke, bound]

end MathlibExt.GameTheory.EntrySpeedCollapse
