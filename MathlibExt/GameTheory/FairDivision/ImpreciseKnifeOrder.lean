/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Which tolerance to use first in an imprecise moving-knife procedure -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ImpreciseKnifeOrder

/-- **Guaranteed fraction at a calling stage with two-sided error.** A requested share
$x$ lies between $e$ and $1-e$. Receiving the piece can yield as little as $x-e$;
losing it to an earlier call can leave as little as $1-x-e$ of current value. The
continuation guarantees fraction $g$ of what remains. Both adverse endpoints are
allowed, so the smaller outcome is the relevant guarantee. The error is measured in
fractions of current remaining value, not of the original cake.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.3 and Lemma 11.1.4, p. 194,
concern a safe precise call. The positive-tolerance stage is defined here. -/
def stage (e g x : ℝ) := min (x - e) ((1 - x - e) * g)

/-- **Put the smaller of two positive errors first.** Assume $0<e,f<1/2$ and a positive
terminal guarantee $g≤1$. Set $V(e,g)=(1-2e)g/(1+g)$. Calling for $e+V(e,g)$ is the
unique best admissible notice at a stage with continuation $g$. Across two successive
stages the optimal guarantee in order $e,f$ is $V(e,V(f,g))$. Both notices are fixed
at an achieving pair. The reciprocal of this guarantee minus the reciprocal in the
reversed order is $1/(1-2e)-1/(1-2f)$, independently of $g$. Thus the better ordering
is strict for unequal tolerances, even though both orders use exactly the same devices.
No noiseless proportional-share guarantee is part of the comparison.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 11.1.4, p. 194, bounds the safe share
for exact stopping. The tolerance-order comparison is derived here. -/
theorem order (e f g : ℝ) (er : e ∈ Set.Ioo 0 (1 / 2)) (fr : f ∈ Set.Ioo 0 (1 / 2))
    (endgame : g ∈ Set.Ioc 0 1) :
    let val := fun a z : ℝ => (1 - 2 * a) * z / (1 + z); let call := fun a z => a + val a z
    let EF := val e (val f g); let FE := val f (val e g)
    let ok := fun a x : ℝ => x ∈ Set.Icc a (1 - a)
    (∃ x y, ok e x ∧ ok f y ∧ stage e (stage f g y) x=EF) ∧
      (∀ x y, ok e x → ok f y → stage e (stage f g y) x ≤ EF ∧
        (stage e (stage f g y) x=EF ↔ x=call e (val f g) ∧ y=call f g)) ∧
      1 / EF - 1 / FE=1 / (1 - 2 * e) - 1 / (1 - 2 * f) ∧ (EF < FE ↔ f < e) := by
  intro val call EF FE ok
  have ev : 0 < 1 - 2 * e := by linarith [er.2]
  have fv : 0 < 1 - 2 * f := by linarith [fr.2]
  have lemma' a z (aa : 0 < 1 - 2 * a) (zz : 0 < z) :
      ok a (call a z) ∧ stage a z (call a z)=val a z ∧
        ∀ x, stage a z x ≤ val a z ∧ (stage a z x=val a z ↔ x=call a z) := by
    have den : 0 < 1 + z := by linarith
    have vpos : 0 < val a z := div_pos (mul_pos aa zz) den
    have prod : val a z * (1 + z)=(1 - 2 * a) * z := div_mul_cancel₀ _ den.ne'
    have right : (1 - call a z - a) * z=val a z := by dsimp only [call]; linarith only [prod]
    have room : 0 < 1 - call a z - a := pos_of_mul_pos_left (right ▸ vpos) zz.le
    have eq : stage a z (call a z)=val a z := by
      dsimp only [stage]; rw [right]; dsimp only [call]; simp
    refine ⟨⟨by dsimp [call]; linarith only [vpos], by linarith only [room]⟩, eq, ?_⟩
    intro x; rcases lt_trichotomy x (call a z) with lt|at'|gt
    · have h := min_le_left (x - a) ((1 - x - a) * z)
      change stage a z x ≤ _ at h; dsimp only [call] at lt
      have l : stage a z x < val a z := by linarith only [h, lt]
      exact ⟨l.le, iff_of_false l.ne lt.ne⟩
    · rw [at', eq]; simp
    · have h := min_le_right (x - a) ((1 - x - a) * z); change stage a z x ≤ _ at h
      have r := mul_lt_mul_of_pos_right (sub_lt_sub_right (sub_lt_sub_left gt 1) a) zz
      have l : stage a z x < val a z := by linarith only [right, r, h]
      exact ⟨l.le, iff_of_false l.ne gt.ne'⟩
  have gp := endgame.1; have dn : 0 < 1 + g := by linarith
  have vg : 0 < val f g := div_pos (mul_pos fv gp) dn
  have ve : 0 < val e g := div_pos (mul_pos ev gp) dn
  obtain ⟨inner, ie, ib⟩ := lemma' f g fv gp
  obtain ⟨outer, oe, ob⟩ := lemma' e (val f g) ev vg
  have ef : 0 < EF := div_pos (mul_pos ev vg) (by linarith)
  have fe : 0 < FE := div_pos (mul_pos fv ve) (by linarith)
  have reciprocal : 1 / EF - 1 / FE=1 / (1 - 2 * e) - 1 / (1 - 2 * f) := by
    dsimp only [EF, FE, val]; field_simp [ev.ne', fv.ne', gp.ne', dn.ne']; ring
  refine ⟨⟨_, _, outer, inner, by rw [ie, oe]⟩, ?_, reciprocal, ?_⟩
  · intro x y hx _; have lo := (ib y).1
    have non : 0 ≤ 1 - x - e := by linarith only [hx.2]
    have le : stage e (stage f g y) x ≤ stage e (val f g) x :=
      min_le_min_left _ (mul_le_mul_of_nonneg_left lo non)
    have bound := le.trans (ob x).1; refine ⟨bound,⟨?_, ?_⟩⟩
    · intro h; have atX := (ob x).2.1 (le_antisymm (ob x).1 (by change EF ≤ _; rw [← h]; exact le))
      refine ⟨atX, (ib y).2.1 (le_antisymm lo ?_)⟩
      by_contra! below; have room : 0 < 1 - x - e := by
        by_contra! neg; have z := le_antisymm neg non
        have m := min_le_right (x - e) ((1 - x - e) * stage f g y); change stage e _ x ≤ _ at m
        rw [z, zero_mul, h] at m; linarith only [m, ef]
      have strict := mul_lt_mul_of_pos_left below room
      have r : (1 - x - e) * val f g=EF := by
        rw [atX]; dsimp [call, EF, val]; field_simp [dn.ne']; ring
      have m := min_le_right (x - e) ((1 - x - e) * stage f g y); change stage e _ x ≤ _ at m
      linarith only [strict, r, h, m]
    · rintro ⟨rfl, rfl⟩; rw [ie, oe]
  · have inv (x y : ℝ) (xp : 0 < x) (yp : 0 < y) : 1 / x < 1 / y ↔ y < x := by
      rw [div_lt_div_iff₀ xp yp]; simp
    rw [← inv FE EF fe ef]; constructor
    · intro h; have step : 1 / (1 - 2 * f) < 1 / (1 - 2 * e) := by linarith only [reciprocal, h]
      have z := (inv _ _ fv ev).1 step; linarith only [z]
    · intro h; have z : 1 - 2 * e < 1 - 2 * f := by linarith only [h]
      linarith only [reciprocal, (inv _ _ fv ev).2 z]

end MathlibExt.GameTheory.ImpreciseKnifeOrder
