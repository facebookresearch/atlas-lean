/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Paying the lowest label that was chosen only once -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LowestSingletonFallback

/-- **Returns to the three pure entries in a lowest-singleton number lottery.**
Three players independently choose a label. The smallest label chosen exactly once
wins, and if no label is unique nothing is paid. The first two prizes are one;
the last is $t$. Against two rivals with the same label probabilities $p,q,r$,
picking label one needs both rivals elsewhere. For label two they must either
both pick one or both pick three; for label three both must pick one or both two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns mixed
profiles. The singleton prize rule and the three returns are specified here. -/
def returns (t p q r : ℝ) : Fin 3 → ℝ := ![(q + r) ^ 2, p ^ 2 + r ^ 2, t * (p ^ 2 + q ^ 2)]

/-- **The fallback label enters exactly above half prize, with a linear frequency ratio.**
For any positive third prize $t$, a common probability vector is a symmetric
equilibrium if every used label earns at least as much as each alternative against
two independent rivals using that vector. For $t≤1/2$ only the first two labels
are used, equally often. For $t>1/2$ all three occur and their probabilities are
proportional to $\sqrt{4t-1},1,2t-1$, in order. These exhaust the symmetric
equilibria, including the boundary where a third entry ties without receiving
positive mass. There are no participation fees or correlated entries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the
mixed deviation criterion. The support change and the ratios are derived here. -/
theorem entries (t p q r : ℝ) (prize : 0 < t) :
    let W := returns t p q r; let d := Real.sqrt (4 * t - 1)
    let eq := 0≤p ∧ 0≤q ∧ 0≤r ∧ p + q + r=1 ∧ (0<p → W 1≤W 0 ∧ W 2≤W 0) ∧
      (0<q → W 0≤W 1 ∧ W 2≤W 1) ∧ (0<r → W 0≤W 2 ∧ W 1≤W 2)
    eq ↔ (t≤1 / 2 ∧ p=1 / 2 ∧ q=1 / 2 ∧ r=0) ∨
      (1 / 2<t ∧ q=1 / (d + 2 * t) ∧ p=d * q ∧ r=(2 * t - 1) * q) := by
  intro W d eq
  change (0≤p ∧ 0≤q ∧ 0≤r ∧ p + q + r=1 ∧
    (0<p → p ^ 2 + r ^ 2≤(q + r) ^ 2 ∧ t * (p ^ 2 + q ^ 2)≤(q + r) ^ 2) ∧
    (0<q → (q + r) ^ 2≤p ^ 2 + r ^ 2 ∧ t * (p ^ 2 + q ^ 2)≤p ^ 2 + r ^ 2) ∧
    (0<r → (q + r) ^ 2≤t * (p ^ 2 + q ^ 2) ∧ p ^ 2 + r ^ 2≤t * (p ^ 2 + q ^ 2))) ↔ _
  constructor
  · rintro ⟨np, nq, nr, sum, hp, hq, hr⟩
    have pp : 0<p := by
      by_contra no; have z : p=0 := by linarith
      subst p
      by_cases q0 : q=0
      · subst q; have pos : 0<r := by linarith
        have e := (hr pos).1; nlinarith only [e, sum]
      · have pos := lt_of_le_of_ne nq (Ne.symm q0); have e := (hq pos).1
        nlinarith only [e, sq_pos_of_pos pos, mul_nonneg nq nr]
    have qp : 0<q := by
      by_contra no; have z : q=0 := by linarith
      rw [z] at hp
      nlinarith only [(hp pp).1, sq_pos_of_pos pp]
    have first := le_antisymm (hp pp).1 (hq qp).1
    have sq : p ^ 2=q ^ 2 + 2 * q * r := by nlinarith only [first]
    by_cases none : r=0
    · subst r; have product : (p - q) * (p + q)=0 := by nlinarith only [sq]
      have pq := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (add_pos pp qp).ne')
      have half : q=1 / 2 := by linarith only [pq, sum]
      refine Or.inl ⟨?_, by linarith, half, rfl⟩
      have test := (hq qp).2; rw [pq, half] at test; linarith only [test]
    · have rp := lt_of_le_of_ne nr (Ne.symm none)
      have second := le_antisymm (hq qp).2 (hr rp).2; rw [sq] at second
      have prod : (q + r) * (q + r - 2 * t * q)=0 := by nlinarith only [second]
      have ratio := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (add_pos qp rp).ne')
      have rr : r=(2 * t - 1) * q := by linarith only [ratio]
      have th : 1 / 2<t := by
        by_contra no
        nlinarith only [rr, rp, mul_nonpos_of_nonpos_of_nonneg (show 2 * t - 1≤0 by linarith) nq]
      have ds : d ^ 2=4 * t - 1 := Real.sq_sqrt (by linarith only [th])
      have dn : 0≤d := Real.sqrt_nonneg _
      have equal : p=d * q := by
        have zz : (p - d * q) * (p + d * q)=0 := by
          rw [rr] at sq; nlinarith only [sq, congrArg (fun z : ℝ => z * q ^ 2) ds]
        have nz := add_pos_of_pos_of_nonneg pp (mul_nonneg dn nq)
        exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right nz.ne')
      refine Or.inr ⟨th, (eq_div_iff (show 0<d + 2 * t by positivity).ne').2 ?_, equal, rr⟩
      nlinarith only [sum, equal, rr]
  · rintro (⟨lim, rfl, rfl, rfl⟩|⟨th, share, pe, re⟩)
    · norm_num; linarith only [lim]
    · have dp : 0<d := Real.sqrt_pos.2 (by linarith only [th])
      have ds : d ^ 2=4 * t - 1 := Real.sq_sqrt (by linarith only [th])
      have qp : 0<q := share ▸ one_div_pos.mpr (by positivity)
      have sum := (eq_div_iff (show 0<d + 2 * t by positivity).ne').1 share
      have root : p ^ 2=(4 * t - 1) * q ^ 2 := by rw [pe, mul_pow, ds]
      have a : p ^ 2 + r ^ 2=(q + r) ^ 2 := by rw [re, root]; ring
      have b : t * (p ^ 2 + q ^ 2)=p ^ 2 + r ^ 2 := by rw [root, re]; ring
      refine ⟨pe ▸ (mul_pos dp qp).le, qp.le, re ▸ (mul_pos (by linarith) qp).le, ?_, ?_, ?_, ?_⟩
      · nlinarith only [pe, re, sum]
      all_goals intro _; rw [b, a]; exact ⟨le_rfl, le_rfl⟩

end MathlibExt.GameTheory.LowestSingletonFallback
