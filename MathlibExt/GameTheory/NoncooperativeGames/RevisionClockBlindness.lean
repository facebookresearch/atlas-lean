/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Revision clocks that are invisible in individual choice frequencies -/

@[expose] public section
namespace MathlibExt.GameTheory.RevisionClockBlindness

/-- **A random unilateral best-reply update.** Two players choose bits. The first
prefers agreement and the second disagreement. Select the first to revise with chance
$a$, independently of the current actions. The chosen player uses its preferred reply
with probability $1-e$ and the opposite reply otherwise; the other bit is unchanged.
Joint laws list outcomes $00,01,10,11$. No observation of who was selected is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The stochastic revision rule and its clock are defined here. -/
def step (a e : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let x := P 2 + P 3; let y := P 1 + P 3; let X := P 0 + P 1; let Y := P 0 + P 2
  ![a * Y * (1 - e) + (1 - a) * X * e, a * y * e + (1 - a) * X * (1 - e),
    a * Y * e + (1 - a) * x * (1 - e), a * y * (1 - e) + (1 - a) * x * e]

/-- **The same individual frequencies conceal opposite welfare rankings.** For
$0<a<1$ and $0<e<1/2$ the stationary law is unique. Each player uses each bit half the
time, for every clock. Nevertheless the agreement probability is $D=e+a(1-2e)$, even
after one update from any initial law. The first player, paid one on agreement, earns
more than the second, paid one on disagreement, exactly for $a>1/2$. Interchanging
the two revision probabilities reverses the payoff difference without changing the
individual frequencies. With known error rate the agreement probability identifies $a$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
choices. The clock-invariant marginals and clock-dependent welfare are proved here. -/
theorem clock (a e : ℝ) (both : a ∈ Set.Ioo 0 1) (noise : e ∈ Set.Ioo 0 (1 / 2)) :
    let prob := fun P : Fin 4 → ℝ => (∀ i, 0≤P i) ∧ P 0 + P 1 + P 2 + P 3=1
    let D := fun b => e + b * (1 - 2 * e)
    let law := fun b => (![D b / 2, (1 - D b) / 2, (1 - D b) / 2, D b / 2] : Fin 4 → ℝ)
    (∀ P, prob P → (step a e P) 0 + (step a e P) 3=D a) ∧
      prob (law a) ∧ (∀ P, prob P → (step a e P=P ↔ P=law a)) ∧
      (∀ b, (law b) 2 + (law b) 3=1 / 2 ∧ (law b) 1 + (law b) 3=1 / 2) ∧
      (D a>1 - D a ↔ 1 / 2<a) ∧ D (1 - a)=1 - D a ∧ (D a - e) / (1 - 2 * e)=a := by
  intro prob D law
  let k := 1 - 2 * e; have kp : 0<k := by dsimp [k]; linarith only [noise.2]
  have bounds : D a ∈ Set.Icc 0 1 := by
    change 0≤e + a * k ∧ e + a * k≤1
    constructor
    · linarith only [mul_pos both.1 kp, noise.1]
    · have h := mul_pos (sub_pos.mpr both.2) kp; dsimp [k] at h ⊢; linarith only [h, noise.1]
  have mass : prob (law a) := by
    constructor
    · intro i; fin_cases i <;> dsimp only [law] <;> norm_num <;> linarith only [bounds.1, bounds.2]
    · dsimp [law]; ring
  have stay : step a e (law a)=law a := by
    funext i; fin_cases i <;> dsimp [step, law, D] <;> ring
  have agreement (P : Fin 4 → ℝ) (h : prob P) : step a e P 0 + step a e P 3=D a := by
    have last : P 0=1 - P 1 - P 2 - P 3 := by linarith only [h.2]
    dsimp [step, D]; rw [last]; ring
  refine ⟨agreement, mass, ?_, ?_, ?_, ?_, ?_⟩
  · intro P h; constructor
    · intro eq; let x := P 2 + P 3; let y := P 1 + P 3
      have last : P 0=1 - P 1 - P 2 - P 3 := by linarith only [h.2]
      have xx : x=e + k * y := by
        have f := congrFun eq 2; have g := congrFun eq 3; dsimp [step] at f g
        apply mul_left_cancel₀ both.1.ne'; dsimp [x, y, k]; rw [last] at f; linarith only [f, g]
      have yy : y=1 - e - k * x := by
        have f := congrFun eq 1; have g := congrFun eq 3; dsimp [step] at f g
        apply mul_left_cancel₀ (sub_pos.mpr both.2).ne'; dsimp [x, y, k]; rw [last] at f
        linarith only [f, g]
      have half : x=1 / 2 := by
        apply mul_left_cancel₀ (show (1 + k ^ 2 : ℝ)≠0 by positivity)
        dsimp [k] at xx yy ⊢; linear_combination xx + (1 - 2 * e) * yy
      have half' : y=1 / 2 := by rw [yy, half]; dsimp [k]; ring
      have ag := agreement P h; rw [eq] at ag; dsimp [x, y] at half half'
      funext i; fin_cases i <;> dsimp [law] <;> linarith only [half, half', ag, h.2]
    · rintro rfl; exact stay
  · intro b; dsimp [law]; constructor <;> ring
  · have eq : D a - (1 - D a)=k * (2 * a - 1) := by dsimp [D, k]; ring
    constructor
    · intro better; have x : 0<k * (2 * a - 1) := by rw [← eq]; linarith only [better]
      have y := (mul_pos_iff_of_pos_left kp).1 x; linarith only [y]
    · intro large; have x := mul_pos kp (show 0<2 * a - 1 by linarith only [large])
      linarith only [x, eq]
  · dsimp [D]; ring
  · dsimp [D]; apply (div_eq_iff kp.ne').2; ring

end MathlibExt.GameTheory.RevisionClockBlindness
