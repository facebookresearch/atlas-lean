/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Recovering the bye lottery from two cyclic tournaments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DilutedBoutByes

/-- **One name's championship chance under a cyclic comparison rule.** In a
three-name cycle every favorite wins its match with probability $p$, independently
across rounds. The other two names play first; the winner faces the name with a bye.
A name with a bye wins either when both favorites win or when both lose. Without a
bye it needs one favored and one unfavored win, in either order. Here $b$ is that
name's bye probability. The board records only the ultimate winner, not the agenda.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
outcome. The cycle, bye and independent bouts are specified here. -/
def champion (p b : ℝ) := b * (p * p + (1 - p) * (1 - p)) + (1 - b) * p * (1 - p)

/-- **Diluting comparisons reveals whether uneven championships come from the bye lottery.**
In a second three-name tournament independently replace each bout by a fair coin
with probability one half. Use exactly the same bye probabilities in both formats.
For each name, four times its second champion frequency minus its ordinary frequency
recovers its bye probability after a fixed affine rescaling. Hence two candidate
models with favored win probabilities between one half and one have identical
complete readings just when their bye probabilities coincide and either the favored
win probabilities coincide or every name has bye chance one third. In that last
case both champion tables are uniform regardless of the favored-win probability;
uniform ordinary champion frequencies already force that exceptional bye lottery.
The statements apply to the individual probabilities without requiring an estimate
of a discarded first-round result.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregation
into a choice. The two tournament formats and the identification result are derived here. -/
theorem identify (p q : ℝ) (P : p ∈ Set.Icc (1 / 2) 1) (Q : q ∈ Set.Icc (1 / 2) 1)
    (b c : Fin 3 → ℝ) :
    let weak := fun v : ℝ => (v + 1 / 2) / 2
    let seen := fun v (w : Fin 3 → ℝ) i => (champion v (w i), champion (weak v) (w i))
    (∀ i, b i=(4 * (4 * (seen p b i).2 - (seen p b i).1) - 3) / 3) ∧
      ((∀ i, seen p b i=seen q c i) ↔ b=c ∧ (p=q ∨ ∀ i, b i=1 / 3)) ∧
        ((∀ i, champion p (b i)=1 / 3) ↔ ∀ i, b i=1 / 3) := by
  intro weak seen
  have inverse r s : s=(4 * (4 * champion (weak r) s - champion r s) - 3) / 3 := by
    dsimp [weak, champion]; ring
  have flat r : champion r (1 / 3)=1 / 3 := by dsimp [champion]; ring
  have id r s : 12 * (champion r s - 1 / 3)=(3 * s - 1) * (1 + 3 * (2 * r - 1) ^ 2) := by
    dsimp [champion]; ring
  constructor
  · intro i; exact inverse p (b i)
  constructor
  · constructor
    · intro eq; have same : b=c := by
        funext i; have v := congrArg Prod.fst (eq i); have w := congrArg Prod.snd (eq i)
        change champion p (b i)=champion q (c i) at v
        change champion (weak p) (b i)=champion (weak q) (c i) at w
        calc b i = _ := inverse p (b i)
             _ = c i := by rw [v, w,← inverse]
      subst c; refine ⟨rfl, ?_⟩; by_cases yes : p=q
      · exact Or.inl yes
      right; intro i; have e := congrArg Prod.fst (eq i)
      change champion p (b i)=champion q (b i) at e
      have gap : (3 * b i - 1) * (p - q) * (p + q - 1)=0 := by
        dsimp [champion] at e; nlinarith only [e]
      have pos : p + q - 1≠0 := by intro zero; exact yes (by linarith only [P.1, Q.1, zero])
      have g := (mul_eq_zero.mp gap).resolve_right pos
      have z := (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr yes)
      linarith only [z]
    · rintro ⟨rfl, h⟩ i; rcases h with rfl|u
      · rfl
      · simp only [seen, u i, flat]
  · constructor
    · intro h i; have e := id p (b i); rw [h i, sub_self, mul_zero] at e
      have z := (mul_eq_zero.mp e.symm).resolve_right (by positivity : 1 + 3 * (2 * p - 1) ^ 2≠0)
      linarith only [z]
    · intro h i; rw [h, flat]

end MathlibExt.GameTheory.DilutedBoutByes
