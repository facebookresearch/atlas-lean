/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Effort targets with only a count of successful tasks -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnlabeledTaskFrontier

/-- **Expected payoff under an anonymous two-task count contract.** One worker
chooses independent success probabilities $x,y$ in the unit square. Private costs
are $(ax)^2/2$ and $(by)^2/2$. After subtracting the payment for no success, the
one-success and two-success payments are $u$ and $2u+v$ respectively; neither can
use the identity of a successful task. These real increments may be translated by
an arbitrary fixed payment without changing any choice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
payoff comparisons. The count schedule and heterogeneous tasks are specified here. -/
def net (a b u v x y : ℝ) := u * (x + y) + v * x * y - ((a * x) ^ 2 + (b * y) ^ 2) / 2

/-- **The costly task cannot absorb more cost-adjusted effort at an interior target.**
Let $a>b>0$ and prescribe $0<x<y<1$. Among real anonymous count incentives, the
only candidate interaction is $V=(a^2x-b^2y)/(y-x)$ and the only candidate first
increment is $U=a^2x-Vy$. They implement the target against every feasible pair
exactly when $ax≤by$. With strict inequality the target is the unique best effort
pair. At equality the entire optimal set, including boundary choices, consists of
the feasible pairs $(z,w)$ satisfying $az=bw$. Matching both local marginal costs
therefore does not by itself establish implementation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares admissible
choices. The sharp targeting restriction and equality behavior are obtained here. -/
theorem frontier (a b x y : ℝ) (cost : 0 < b ∧ b < a) (target : 0 < x ∧ x < y ∧ y < 1) :
    let V := (a ^ 2 * x - b ^ 2 * y) / (y - x); let U := a ^ 2 * x - V * y
    let best := fun u v z w : ℝ => z ∈ Set.Icc 0 1 ∧ w ∈ Set.Icc 0 1 ∧
      ∀ i ∈ Set.Icc (0 : ℝ) 1,∀ j ∈ Set.Icc (0 : ℝ) 1, net a b u v i j≤net a b u v z w
    (∀ u v, best u v x y ↔ u=U ∧ v=V ∧ a * x≤b * y) ∧
      (a * x<b * y → ∀ z w, best U V z w ↔ z=x ∧ w=y) ∧
      (a * x=b * y → ∀ z w, best U V z w ↔ z ∈ Set.Icc 0 1 ∧ w ∈ Set.Icc 0 1 ∧ a * z=b * w) := by
  intro V U best; have ap := cost.1.trans cost.2; have bp := cost.1
  have yp := target.1.trans target.2.1; have xh := target.2.1.trans target.2.2
  have X : x ∈ Set.Icc (0 : ℝ) 1 := ⟨target.1.le, xh.le⟩
  have Y : y ∈ Set.Icc (0 : ℝ) 1 := ⟨yp.le, target.2.2.le⟩
  have den := sub_pos.mpr target.2.1
  have cross : V * (y - x)=a ^ 2 * x - b ^ 2 * y := div_mul_cancel₀ _ den.ne'
  have plus : -a * b<V := by
    apply (lt_div_iff₀ den).2
    nlinarith only [mul_pos (sub_pos.mpr cost.2) (add_pos (mul_pos ap target.1) (mul_pos bp yp))]
  have sign : (V - a * b) * (y - x)=(a + b) * (a * x - b * y) := by nlinarith only [cross]
  have feasible : V≤a * b ↔ a * x≤b * y := by
    constructor <;> intro h <;> by_contra no
    · have q := mul_pos (add_pos ap bp) (sub_pos.mpr (lt_of_not_ge no))
      linarith only [q, sign, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) den.le]
    · have q := mul_pos (sub_pos.mpr (lt_of_not_ge no)) den
      linarith only [q, sign, mul_nonpos_of_nonneg_of_nonpos (add_pos ap bp).le (sub_nonpos.mpr h)]
  have diff z w : 2 * (net a b U V x y - net a b U V z w)=
      (a * (z - x)) ^ 2 + (b * (w - y)) ^ 2 - 2 * V * (z - x) * (w - y) := by
    dsimp [net, U]; linear_combination 2 * (w - y) * cross
  have pin u v (h : best u v x y) : u=U ∧ v=V := by
    have slope (c d e : ℝ) (t : ℝ) (inside : t ∈ Set.Ioo 0 1)
        (h : ∀ z ∈ Set.Icc (0 : ℝ) 1,
          c * z + d - (e * z) ^ 2 / 2≤c * t + d - (e * t) ^ 2 / 2) : c=e ^ 2 * t := by
      have loc : IsLocalMax (fun z => c * z + d - (e * z) ^ 2 / 2) t := Filter.eventually_of_mem
        (Ioo_mem_nhds inside.1 inside.2) (fun z hz => h z ⟨hz.1.le, hz.2.le⟩)
      have id : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id t
      have der := ((id.const_mul c).add_const d).sub (((id.const_mul e).pow 2).div_const 2)
      have dr : HasDerivAt (fun z : ℝ => c * z + d - (e * z) ^ 2 / 2) (c - e ^ 2 * t) t := by
        convert der using 1; ring
      have q := loc.deriv_eq_zero; rw [dr.deriv] at q; linarith only [q]
    have A := slope (u + v * y) (u * y - (b * y) ^ 2 / 2) a x ⟨target.1, xh⟩ (fun z hz => by
      have r := h.2.2 z hz y Y; dsimp [net] at r; linarith only [r])
    have B := slope (u + v * x) (u * x - (a * x) ^ 2 / 2) b y ⟨yp, target.2.2⟩ (fun z hz => by
      have r := h.2.2 x X z hz; dsimp [net] at r; linarith only [r])
    have e : v=V := (eq_div_iff den.ne').2 (by linarith only [A, B])
    rw [e] at A; exact ⟨by dsimp [U]; linarith only [A], e⟩
  have support (h : V≤a * b) : best U V x y := by
    refine ⟨X, Y, ?_⟩; intro z _ w _; have d := diff z w
    rcases le_total 0 ((z - x) * (w - y)) with pos|neg
    · nlinarith only [d, sq_nonneg (a * (z - x) - b * (w - y)), mul_nonneg (sub_nonneg.mpr h) pos]
    · nlinarith only [d, sq_nonneg (a * (z - x) + b * (w - y)), mul_nonpos_of_nonneg_of_nonpos
        (show 0≤a * b + V by linarith only [plus]) neg]
  have necessity (h : best U V x y) : V≤a * b := by
    let t := min ((1 - x) / b) ((1 - y) / a)
    have tp : 0<t := lt_min (div_pos (sub_pos.mpr xh) bp) (div_pos (sub_pos.mpr target.2.2) ap)
    have l := (le_div_iff₀ bp).1 (min_le_left ((1 - x) / b) ((1 - y) / a))
    have r := (le_div_iff₀ ap).1 (min_le_right ((1 - x) / b) ((1 - y) / a))
    have wz : x + t * b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg target.1.le (mul_nonneg tp.le bp.le), by linarith only [l]⟩
    have ww : y + t * a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg yp.le (mul_nonneg tp.le ap.le), by linarith only [r]⟩
    have z := h.2.2 _ wz _ ww; have e := diff (x + t * b) (y + t * a)
    by_contra no; have strict := mul_pos (mul_pos (mul_pos tp tp) (mul_pos ap bp))
      (sub_pos.mpr (lt_of_not_ge no)); nlinarith only [strict, z, e]
  refine ⟨?_, ?_, ?_⟩
  · intro u v; constructor
    · intro h; obtain ⟨rfl, rfl⟩ := pin u v h; exact ⟨rfl, rfl, feasible.1 (necessity h)⟩
    · rintro ⟨rfl, rfl, l⟩; exact support (feasible.2 l)
  · intro strict z w; constructor
    · intro h; have d := diff z w; have hi := h.2.2 x X y Y
      have vlt : V<a * b := by
        have e := mul_neg_of_pos_of_neg (add_pos ap bp) (sub_neg.mpr strict)
        by_contra no; have q := mul_nonneg (sub_nonneg.mpr (le_of_not_gt no)) den.le
        linarith only [e, q, sign]
      have zero : (z - x) * (w - y)=0 := by
        rcases lt_trichotomy ((z - x) * (w - y)) 0 with neg|eq|pos
        · have bad := mul_neg_of_pos_of_neg (show 0<a * b + V by linarith only [plus]) neg
          nlinarith only [d, hi, bad, sq_nonneg (a * (z - x) + b * (w - y))]
        · exact eq
        · have bad := mul_pos (sub_pos.mpr vlt) pos
          nlinarith only [d, hi, bad, sq_nonneg (a * (z - x) - b * (w - y))]
      rw [show 2 * V * (z - x) * (w - y)=2 * V * ((z - x) * (w - y)) by ring, zero, mul_zero] at d
      have l : a * (z - x)=0 := by
        nlinarith only [d, hi, sq_nonneg (b * (w - y)), sq_nonneg (a * (z - x))]
      have r : b * (w - y)=0 := by
        nlinarith only [d, hi, sq_nonneg (b * (w - y)), sq_nonneg (a * (z - x))]
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left ap.ne'),
        sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left bp.ne')⟩
    · rintro ⟨rfl, rfl⟩; exact support (feasible.2 strict.le)
  · intro line z w; have v : V=a * b := by
      rw [line, sub_self, mul_zero] at sign
      exact sub_eq_zero.mp ((mul_eq_zero.mp sign).resolve_right den.ne')
    have all i j : 2 * (net a b U V x y - net a b U V i j)=(a * i - b * j) ^ 2 := by
      rw [diff, v]
      linear_combination (a * x - b * y - 2 * (a * i - b * j)) * (sub_eq_zero.mpr line)
    constructor
    · intro h; have hi := h.2.2 x X y Y; have eq := all z w
      exact ⟨h.1, h.2.1, by nlinarith only [hi, eq, sq_nonneg (a * z - b * w)]⟩
    · rintro ⟨zz, ww, h⟩; refine ⟨zz, ww, ?_⟩; intro i _ j _
      have eq := all z w; rw [h, sub_self, zero_pow (by decide : 2≠0)] at eq
      linarith only [eq, all i j, sq_nonneg (a * i - b * j)]

end MathlibExt.GameTheory.UnlabeledTaskFrontier
