/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Costly risk in a winner-takes-all contest -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankTournamentRisk

/-- **Expected net prize for the first of three contestants.** Each contestant either
scores one for certain, or pays $c$ and independently scores two with probability $p$
and zero otherwise. The unit prize is split equally among all contestants attaining
the highest realized score, even when all scores are zero. Each Boolean action is true
for the gamble. A contestant pays only its own fee, regardless of the score or prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The independent score draws and tied-prize settlement are defined here. -/
def net (p c : ℝ) (r s t : Bool) :=
  let draw := fun (a : Bool) (f : Fin 3 → ℝ) => if a then p * f 2 + (1 - p) * f 0 else f 1
  let prize := fun x y z : Fin 3 => if x<y ∨ x<z then (0 : ℝ) else
    1 / (1 + (if x=y then 1 else 0) + (if x=z then 1 else 0))
  draw r (fun x => draw s (fun y => draw t (fun z => prize x y z))) - (if r then c else 0)

/-- **Paying for a lower expected score can be strictly dominant and harm everyone.**
Let $0<p<1/2$ and $c>0$. The gamble has mean $2p<1$. Against every pair of rival choices
it is strictly preferable to safety exactly when $c<1/3-(1-p)^2$. The binding comparison
is against two gamblers; at equality strict dominance fails. A positive fee permitting
strict dominance exists exactly when $3(1-p)^2<1$. In the strict region the only pure
equilibrium has everyone gamble. All three then earn $1/3-c$ rather than the $1/3$
each would get at universal safety. Neither the fee nor mean score is part of the rank.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests pure equilibrium.
The dominance window and loss at the unique equilibrium are proved here. -/
theorem dominance (p c : ℝ) (range : p ∈ Set.Ioo 0 (1 / 2)) (fee : 0 < c) :
    let T := 1 / 3 - (1 - p) ^ 2
    let dom := fun d : ℝ => ∀ s t, net p d false s t < net p d true s t
    let noDev := fun r s t => ∀ a, net p c a s t ≤ net p c r s t
    2 * p<1 ∧ (∀ d, dom d ↔ d<T) ∧ ((∃ d>0, dom d) ↔ 3 * (1 - p) ^ 2<1) ∧
      (dom c → (∀ r s t, noDev r s t ∧ noDev s r t ∧ noDev t r s ↔
        r=true ∧ s=true ∧ t=true) ∧
        net p c true true true=1 / 3 - c ∧ net p c false false false=1 / 3 ∧
        net p c true true true < net p c false false false) := by
  intro T dom noDev
  have law d : dom d ↔ d<T := by
    constructor
    · intro h; have both := h true true; norm_num [net] at both; dsimp [T]; linarith only [both]
    · intro h s t; dsimp [T] at h; cases s <;> cases t <;> norm_num [net] <;>
        nlinarith only [h, sq_nonneg (p - 1 / 2)]
  refine ⟨by linarith only [range.2], law, ?_, ?_⟩
  · constructor
    · rintro ⟨d, dp, yes⟩; have e := (law _).1 yes; dsimp [T] at e; linarith only [dp, e]
    · intro h; have pos : 0<T := by dsimp [T]; linarith only [h]
      exact ⟨T / 2, by linarith only [pos], (law _).2 (by linarith only [pos])⟩
  · intro yes
    have best r s t : noDev r s t ↔ r=true := by
      cases r
      · constructor
        · intro h; exact ((yes s t).not_ge (h true)).elim
        · intro h; contradiction
      · refine ⟨fun _ => rfl, ?_⟩; intro _ a; cases a
        · exact (yes s t).le
        · exact le_rfl
    have risk : net p c true true true=1 / 3 - c := by norm_num [net]; ring
    have safe : net p c false false false=1 / 3 := by norm_num [net]
    exact ⟨fun r s t => by rw [best, best, best], risk, safe, by linarith only [risk, safe, fee]⟩

end MathlibExt.GameTheory.RankTournamentRisk
