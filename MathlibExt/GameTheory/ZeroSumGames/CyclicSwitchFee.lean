/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Security play after a public move in a cyclic contest -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicSwitchFee

/-- **Worst expected loss at a public preceding move.** In a three-action cyclic
contest award one for winning, minus one for losing and zero for tying. Label the
previous action zero. The player's lottery stays there with probability $x$, goes
to action two with probability $z$, and goes to action one with probability $1-x-z$.
The opponent knows these probabilities but not the draw. Take the greatest expected
loss over its three possible replies and add the positive fee $c$ for a switch,
weighted by the probability of switching. The action labels rotate with the previous move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.1.3, p. 139, describes the underlying
cyclic contest. The public previous move and fee are specified here. -/
def loss (c x z : ℝ) := max (x - z) (max (x + 2 * z - 1) (1 - 2 * x - z)) + c * (1 - x)

/-- **One switching direction disappears before the optimal lottery stops switching.**
For any strictly positive fee, consider all probability triples on the three actions.
Below fee one, only uniform play is secure in the sense of minimizing worst expected
loss. Between one and two the unique best lottery stays with probability two thirds
and otherwise uses action two. Above two it always stays. At one, every mixture of
the first two displayed lotteries is best and nothing else; at two the same holds for
the last two lotteries. The characterization conditions on the publicly known last
action and does not claim a result about unobserved histories.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.1.3, p. 139, concerns the cyclic
payoffs. The positive-fee support changes and the boundary faces are derived here. -/
theorem phases (c : ℝ) (fee : 0 < c) :
    let ok := fun x z : ℝ => 0≤x ∧ 0≤z ∧ x + z≤1
    ∀ x z, (ok x z ∧ ∀ u v, ok u v → loss c x z≤loss c u v) ↔
      (c≤1 ∧ x=1 / 3 ∧ z=1 / 3) ∨ (c=1 ∧ x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧ z=1 / 3) ∨
      (c ∈ Set.Icc (1 : ℝ) 2 ∧ x=2 / 3 ∧ z=1 / 3) ∨
      (c=2 ∧ x ∈ Set.Icc (2 / 3 : ℝ) 1 ∧ z=1 - x) ∨ (2≤c ∧ x=1 ∧ z=0) := by
  intro ok x z
  let D := fun x z : ℝ => max (x - z) (max (x + 2 * z - 1) (1 - 2 * x - z))
  have bd u v (h : ok u v) : 0≤D u v ∧ u - 1 / 3≤D u v ∧ 2 * u - 1≤D u v := by
    have a : u - v≤D u v := le_max_left ..
    have b : u + 2 * v - 1≤D u v := (le_max_left ..).trans (le_max_right ..)
    have d : 1 - 2 * u - v≤D u v := (le_max_right ..).trans (le_max_right ..)
    exact ⟨by linarith only [a, b, d], by linarith only [a, b], by linarith only [a, h.2.2]⟩
  have face u v (h : ok u v) :
      (D u v=u - 1 / 3 ↔ u ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧ v=1 / 3) ∧
      (D u v=2 * u - 1 ↔ u ∈ Set.Icc (2 / 3 : ℝ) 1 ∧ v=1 - u) := by
    have a : u - v≤D u v := le_max_left ..
    have b : u + 2 * v - 1≤D u v := (le_max_left ..).trans (le_max_right ..)
    have d := bd u v h; constructor <;> constructor
    · intro e
      exact ⟨⟨by linarith only [e, d.1], by linarith only [e, a, h.2.2]⟩,
        by linarith only [e, a, b]⟩
    · rintro ⟨w, rfl⟩; dsimp [D]; apply le_antisymm _ (le_max_left ..)
      apply max_le le_rfl; apply max_le <;> linarith only [w.1]
    · intro e
      exact ⟨⟨by linarith only [d.2.1, e], by linarith only [h.2.1, h.2.2]⟩,
        by linarith only [a, e, h.2.2]⟩
    · rintro ⟨w, rfl⟩; dsimp [D]; apply le_antisymm
      · apply max_le <;> first | apply max_le <;> linarith only [w.1, w.2] | linarith
      · linarith only [le_max_left (u - (1 - u)) (max (u + 2 * (1 - u) - 1) (1 - 2 * u - (1 - u)))]
  have one u v (h : ok u v) (cc : c≤1) :
      2 * c / 3≤loss c u v ∧ (loss c u v=2 * c / 3 ↔
      (u ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∧ v=1 / 3) ∧ (c=1 ∨ u=1 / 3)) := by
    have t := bd u v h; have e := (face u v h).1
    let g := D u v - (u - 1 / 3); have ng : 0≤g := sub_nonneg.mpr t.2.1
    have eq : loss c u v - 2 * c / 3=c * g + (1 - c) * D u v := by dsimp [g, loss, D]; ring
    have n1 := mul_nonneg fee.le ng; have n2 := mul_nonneg (sub_nonneg.mpr cc) t.1
    refine ⟨by linarith only [eq, n1, n2], ?_⟩; constructor
    · intro z; have g0 : g=0 := by
        by_contra! ne; have p := mul_pos fee (lt_of_le_of_ne ng (Ne.symm ne)); linarith
      have ed : D u v=u - 1 / 3 := sub_eq_zero.mp g0; refine ⟨e.1 ed, ?_⟩
      by_cases h1 : c=1
      · exact Or.inl h1
      · right; have prod : (1 - c) * D u v=0 := by linarith only [eq, z, n1, n2]
        have d0 := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr (Ne.symm h1))
        linarith only [ed, d0]
    · rintro ⟨p, h1|h1⟩ <;> have q := e.2 p <;> change D u v + c * (1 - u)=_ <;> rw [q, h1] <;> ring
  have mid u v (h : ok u v) (cc : c ∈ Set.Icc (1 : ℝ) 2) :
      (1 + c) / 3≤loss c u v ∧ (loss c u v=(1 + c) / 3 ↔
        (c=2 ∨ D u v=u - 1 / 3) ∧ (c=1 ∨ D u v=2 * u - 1)) := by
    have b := bd u v h
    let a := D u v - (u - 1 / 3); let d := D u v - (2 * u - 1)
    have id : loss c u v - (1 + c) / 3=(2 - c) * a + (c - 1) * d := by dsimp [loss, a, d, D]; ring
    have n1 := mul_nonneg (sub_nonneg.mpr cc.2) (sub_nonneg.mpr b.2.1)
    have n2 := mul_nonneg (sub_nonneg.mpr cc.1) (sub_nonneg.mpr b.2.2)
    refine ⟨by dsimp [a, d] at id; linarith only [id, n1, n2], ?_⟩; constructor
    · intro z; dsimp [a, d] at id
      have t1 := mul_eq_zero.mp
        (show (2 - c) * (D u v - (u - 1 / 3))=0 by linarith only [id, z, n1, n2])
      have t2 := mul_eq_zero.mp
        (show (c - 1) * (D u v - (2 * u - 1))=0 by linarith only [id, z, n1, n2])
      exact ⟨t1.imp (fun t => (sub_eq_zero.mp t).symm) sub_eq_zero.mp,
        t2.imp sub_eq_zero.mp sub_eq_zero.mp⟩
    · rintro ⟨a0, b0⟩
      have az : (2 - c) * a=0 := by rcases a0 with e|e <;> simp [a, e]
      have dz : (c - 1) * d=0 := by rcases b0 with e|e <;> simp [d, e]
      linarith only [id, az, dz]
  have last u v (h : ok u v) (cc : 2≤c) : 1≤loss c u v ∧ (loss c u v=1 ↔
      (u ∈ Set.Icc (2 / 3 : ℝ) 1 ∧ v=1 - u) ∧ (c=2 ∨ u=1)) := by
    have b := bd u v h; have ux : u≤1 := by linarith only [h.2.1, h.2.2]
    have eq : loss c u v - 1=(D u v - (2 * u - 1)) + (c - 2) * (1 - u) := by dsimp [loss, D]; ring
    have n := mul_nonneg (sub_nonneg.mpr cc) (sub_nonneg.mpr ux)
    refine ⟨by linarith only [eq, n, b.2.2], ?_⟩; constructor
    · intro z; have d : D u v=2 * u - 1 := by linarith only [eq, n, b.2.2, z]
      have pr : (c - 2) * (1 - u)=0 := by linarith only [eq, d, z]
      exact ⟨(face _ _ h).2.1 d, (mul_eq_zero.mp pr).imp sub_eq_zero.mp
        (fun u => (sub_eq_zero.mp u).symm)⟩
    · rintro ⟨v, h1|h1⟩ <;> have d := (face _ _ h).2.2 v <;>
        change D u _ + c * (1 - u)=_ <;> rw [d, h1] <;> ring
  have ref0 : loss c (1 / 3) (1 / 3)=2 * c / 3 := by norm_num [loss]; ring
  have ref1 : loss c (2 / 3) (1 / 3)=(1 + c) / 3 := by norm_num [loss]; ring
  have ref2 : loss c 1 0=1 := by norm_num [loss]
  constructor
  · rintro ⟨h, win⟩
    rcases lt_trichotomy c 1 with low|eq|gt
    · have v := win _ _ (by norm_num [ok] : ok (1 / 3) (1 / 3)); rw [ref0] at v
      obtain ⟨s, d⟩ := (one _ _ h low.le).2.1 (le_antisymm v (one _ _ h low.le).1)
      exact Or.inl ⟨low.le, d.resolve_left low.ne, s.2⟩
    · have v := win _ _ (by norm_num [ok] : ok (1 / 3) (1 / 3)); rw [ref0] at v
      have d := ((one _ _ h eq.le).2.1 (le_antisymm v (one _ _ h eq.le).1)).1
      exact Or.inr (Or.inl ⟨eq, d⟩)
    · rcases lt_trichotomy c 2 with m|e|high
      · have cc : c ∈ Set.Icc (1 : ℝ) 2 := ⟨gt.le, m.le⟩
        have v := win _ _ (by norm_num [ok] : ok (2 / 3) (1 / 3)); rw [ref1] at v
        have q := (mid _ _ h cc).2.1 (le_antisymm v (mid _ _ h cc).1)
        have a := q.1.resolve_left m.ne; have b := q.2.resolve_left gt.ne'
        exact Or.inr (Or.inr (Or.inl ⟨cc, by linarith only [a, b], ((face _ _ h).1.1 a).2⟩))
      · have v := win _ _ (by norm_num [ok] : ok 1 0); rw [ref2] at v
        have q := ((last _ _ h e.ge).2.1 (le_antisymm v (last _ _ h e.ge).1)).1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, q⟩)))
      · have v := win _ _ (by norm_num [ok] : ok 1 0); rw [ref2] at v
        obtain ⟨s, d⟩ := (last _ _ h high.le).2.1 (le_antisymm v (last _ _ h high.le).1)
        have xx := d.resolve_left high.ne'
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨high.le, xx, by linarith only [s.2, xx]⟩)))
  · rintro (⟨le, rfl, rfl⟩|⟨eq, s, rfl⟩|⟨s, rfl, rfl⟩|⟨eq, s, rfl⟩|⟨le, rfl, rfl⟩)
    · exact ⟨by norm_num [ok], fun u v h => ref0 ▸ (one u v h le).1⟩
    · have h : ok x (1 / 3) := ⟨by linarith only [s.1], by norm_num, by linarith only [s.2]⟩
      have e := (one _ _ h eq.le).2.2 ⟨⟨s, rfl⟩, Or.inl eq⟩
      exact ⟨h, fun u v h' => e ▸ (one u v h' eq.le).1⟩
    · exact ⟨by norm_num [ok], fun u v h => ref1 ▸ (mid u v h s).1⟩
    · have h : ok x (1 - x) := ⟨by linarith only [s.1], by linarith only [s.2], by linarith⟩
      have e := (last _ _ h eq.ge).2.2 ⟨⟨s, rfl⟩, Or.inl eq⟩
      exact ⟨h, fun u v h' => e.le.trans (last u v h' eq.ge).1⟩
    · exact ⟨by norm_num [ok], fun u v h => ref2.le.trans (last u v h le).1⟩

end MathlibExt.GameTheory.CyclicSwitchFee
