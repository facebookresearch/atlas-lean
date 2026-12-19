/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # A ceiling on the largest check in a two-task incentive contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedJointBonusPayroll

/-- **Net pay for undertaking two labeled tasks with separate effort choices.**
Efforts $x,y$ in the unit square are independent success probabilities. A worker
receives $a$ for the first success, $b$ for the second, plus $s$ if both succeed.
Effort costs are $(x^2+y^2)/2$. There is no fixed transfer. All three awards must be
nonnegative, and the largest possible check is $a+b+s$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
payoffs. The labeled rewards and payment ceiling are specified here. -/
def net (a b s x y : ℝ) := a * x + b * y + s * x * y - (x ^ 2 + y ^ 2) / 2

/-- **A cap on the joint check can make the smaller task add to expected payroll.**
Fix interior efforts $0<p<q$ with $p+q<1$ and a check ceiling $C≥p+q$. Among
all feasible contracts for which the target maximizes net pay on the unit square,
the unique cheapest uses joint bonus $S=\min(p/q,(C-p-q)/(1-p-q))$ and piece rates
$p-Sq$ and $q-Sp$. It makes the target strictly better than every other effort pair.
Its expected payroll is $p^2+q^2-Spq$. This equals just $q^2$ exactly when the ceiling
reaches $p+q+(p/q)(1-p-q)$ or higher, despite both tasks requiring costly effort.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The cap-dependent least payroll is derived here. -/
theorem cheapest (p q C : ℝ) (jobs : 0 < p ∧ p < q ∧ p + q < 1) (ceiling : p + q ≤ C) :
    let I := Set.Icc (0 : ℝ) 1; let g := 1 - p - q
    let S := min (p / q) ((C - p - q) / g); let A := p - S * q; let B := q - S * p
    let bill := fun a b s : ℝ => a * p + b * q + s * p * q
    let ok := fun a b s : ℝ => 0≤a ∧ 0≤b ∧ 0≤s ∧ a + b + s≤C ∧
      ∀ x ∈ I,∀ y ∈ I, net a b s x y≤net a b s p q
    ok A B S ∧ (∀ x y : ℝ, net A B S x y=net A B S p q ↔ x=p ∧ y=q) ∧
      (∀ a b s, ok a b s → bill A B S≤bill a b s ∧ (bill a b s=bill A B S ↔ a=A ∧ b=B ∧ s=S)) ∧
      bill A B S=p ^ 2 + q ^ 2 - S * p * q ∧ (bill A B S=q ^ 2 ↔ p + q + (p / q) * g≤C) := by
  intro I g S A B bill ok; obtain ⟨pp, pq, total⟩ := jobs; have qp := pp.trans pq
  have gp : 0<g := by dsimp [g]; linarith
  have pn : p<1 := by linarith
  have qn : q<1 := by linarith
  have ps : S≤p / q := min_le_left ..; have cs : S≤(C - p - q) / g := min_le_right ..
  have sn : 0≤S := le_min (div_nonneg pp.le qp.le) (div_nonneg (by linarith) gp.le)
  have sl : S<1 := ps.trans_lt ((div_lt_one qp).2 pq)
  have gap x y : 2 * (net A B S p q - net A B S x y)=
      (1 - S) * ((x - p) ^ 2 + (y - q) ^ 2) + S * ((x - p) - (y - q)) ^ 2 := by
    dsimp [A, B, net]; ring
  have optimal x y : net A B S x y≤net A B S p q := by
    nlinarith only [gap x y, mul_nonneg (sub_nonneg.mpr sl.le)
      (add_nonneg (sq_nonneg (x - p)) (sq_nonneg (y - q))),
      mul_nonneg sn (sq_nonneg ((x - p) - (y - q)))]
  have cap := (le_div_iff₀ gp).1 cs
  have own : ok A B S := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ qp).1 ps), ?_, sn, ?_, fun x _ y _ => optimal x y⟩
    · dsimp [B]; nlinarith only [mul_pos (sub_pos.mpr sl) pp, pq]
    · dsimp only [A, B, g] at cap ⊢; nlinarith only [cap]
  have force a b s (h : ok a b s) : a=p - s * q ∧ b=q - s * p ∧ s≤S := by
    obtain ⟨na, _, _, c, opt⟩ := h
    have lp : IsLocalMax (fun x => net a b s x q) p :=
      Filter.eventually_of_mem (Ioo_mem_nhds pp pn) fun x hx =>
        opt x ⟨hx.1.le, hx.2.le⟩ q ⟨qp.le, qn.le⟩
    have lq : IsLocalMax (fun y => net a b s p y) q :=
      Filter.eventually_of_mem (Ioo_mem_nhds qp qn) fun y hy =>
        opt p ⟨pp.le, pn.le⟩ y ⟨hy.1.le, hy.2.le⟩
    have ip : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have iq : HasDerivAt (fun y : ℝ => y) 1 q := hasDerivAt_id q
    have da : HasDerivAt (fun x => net a b s x q) (a + s * q - p) p := by
      convert! ((((ip.const_mul a).add_const (b * q)).add ((ip.const_mul s).mul_const q)).sub
        (((ip.pow 2).add_const (q ^ 2)).div_const 2)) using 1; ring
    have db : HasDerivAt (fun y => net a b s p y) (b + s * p - q) q := by
      convert! ((((iq.const_mul b).const_add (a * p)).add (iq.const_mul (s * p))).sub
        (((iq.pow 2).const_add (p ^ 2)).div_const 2)) using 1; ring
    have e := lp.deriv_eq_zero; have f := lq.deriv_eq_zero; rw [da.deriv] at e; rw [db.deriv] at f
    exact ⟨by linarith, by linarith, le_min ((le_div_iff₀ qp).2 (by linarith))
      ((le_div_iff₀ gp).2 (by dsimp [g]; nlinarith only [c, e, f]))⟩
  have val : bill A B S=p ^ 2 + q ^ 2 - S * p * q := by dsimp [bill, A, B]; ring
  refine ⟨own, ?_, ?_, val, ?_⟩
  · intro x y; constructor
    · intro eq; have z := gap x y; rw [eq] at z
      have h : (x - p) ^ 2 + (y - q) ^ 2≤0 := nonpos_of_mul_nonpos_right (by
        linarith only [z, mul_nonneg sn (sq_nonneg ((x - p) - (y - q)))]) (sub_pos.mpr sl)
      exact ⟨by nlinarith only [h, sq_nonneg (y - q)], by nlinarith only [h, sq_nonneg (x - p)]⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro a b s h; obtain ⟨l, r, lim⟩ := force a b s h
    have diff : bill a b s - bill A B S=(S - s) * (p * q) := by rw [val, l, r]; dsimp [bill]; ring
    refine ⟨by linarith only [diff, mul_nonneg (sub_nonneg.mpr lim) (mul_pos pp qp).le], ?_, ?_⟩
    · intro eq; rw [eq, sub_self] at diff
      have same := sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_right (mul_pos pp qp).ne')
      exact ⟨by rwa [← same] at l, by rwa [← same] at r, same.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  · rw [val]; have e1 : p ^ 2 + q ^ 2 - S * p * q=q ^ 2 ↔ S=p / q := by
      rw [eq_div_iff qp.ne']; constructor <;> intro h
      · apply (mul_left_inj' pp.ne').mp; nlinarith only [h]
      · nlinarith only [congrArg (fun t : ℝ => t * p) h]
    rw [e1]; change min _ _=_ ↔ _; rw [min_eq_left_iff, le_div_iff₀ gp]
    constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.CappedJointBonusPayroll
