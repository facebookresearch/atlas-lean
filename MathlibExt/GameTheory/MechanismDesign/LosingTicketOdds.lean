/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Refunding only the losing contestant's tickets -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LosingTicketOdds

/-- **Expected payoff from buying tickets with a refund only on a loss.** If own
and rival expenditures are $x,y$, winning probability is $x/(x+y)$, the prize is
worth $v$, and a fraction $r$ of the loser's expenditure is returned. The whole
stake is posted up front. Only comparisons against a positive rival stake are used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The loss-contingent refund is specified here. -/
def net (v r x y : ℝ) := (v + r * y) * x / (x + y) - x

/-- **Target odds pin both losing-ticket refunds once total stakes are fixed.**
For positive prize values $v,w$ and a target win share $0<p<1$ for the first
contestant, let $q=1-p$. At positive total stake $t$, the only refund rates inducing
these shares are $(t-vq)/(q^2t)$ and $(t-wp)/(p^2t)$. Requiring both rates in $[0,1]$
restricts $t$ to the interval from $L=\max(vq,wp)$ to the smaller of $vq/(1-q^2)$
and $wp/(1-p^2)$. An empty interval means the target is impossible. Otherwise the
least expected refund bill is attained only at $L$; the bill grows at the strictly
positive rate $p/q+q/p$ as total stakes grow, even though the win shares do not change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
choices. The inverse refund schedule and its cash cost are derived here. -/
theorem design (v w p : ℝ) (values : 0 < v ∧ 0 < w) (share : p ∈ Set.Ioo 0 1) :
    let q := 1 - p; let L := max (v * q) (w * p)
    let H := min (v * q / (1 - q ^ 2)) (w * p / (1 - p ^ 2))
    let A := fun t => (t - v * q) / (q ^ 2 * t); let B := fun t => (t - w * p) / (p ^ 2 * t)
    let ok := fun t a b : ℝ => a ∈ Set.Icc 0 1 ∧ b ∈ Set.Icc 0 1 ∧
      (∀ z≥0, net v a z (q * t)≤net v a (p * t) (q * t)) ∧
      ∀ z≥0, net w b z (p * t)≤net w b (q * t) (p * t)
    let bill := fun t => p * q * t * (A t + B t)
    (∀ t>0,∀ a b, ok t a b ↔ t ∈ Set.Icc L H ∧ a=A t ∧ b=B t) ∧
      (L≤H → ok L (A L) (B L) ∧ ∀ t>0,∀ a b, ok t a b →
        bill t - bill L=(p / q + q / p) * (t - L) ∧ (bill L≤bill t ∧ (bill t=bill L ↔ t=L))) := by
  intro q L H A B ok bill; have pp := share.1; have qp : 0<q := sub_pos.mpr share.2
  have norm : p + q=1 := by dsimp [q]; ring
  have positive := (mul_pos values.1 qp).trans_le (le_max_left (v * q) (w * p))
  have best a v x y (xp : 0<x) (yp : 0<y) :
      (∀ z≥0, net v a z y≤net v a x y) ↔ (v + a * y) * y=(x + y) ^ 2 := by
    let C := (v + a * y) * y - (x + y) ^ 2
    have gap z (nz : 0≤z) : (net v a z y - net v a x y) * ((z + y) * (x + y))=
        (z - x) * (C - (z - x) * (x + y)) := by
      dsimp [net, C]; field_simp [(add_pos_of_nonneg_of_pos nz yp).ne', (add_pos xp yp).ne']; ring
    constructor
    · intro opt; have loc : IsLocalMax (fun z => net v a z y) x :=
        Filter.eventually_of_mem (Ioi_mem_nhds xp) (fun z hz => opt z (le_of_lt hz))
      have id : HasDerivAt (fun z : ℝ => z) 1 x := hasDerivAt_id x
      have der := (((id.const_mul (v + a * y)).div (id.add_const y) (add_pos xp yp).ne').sub id)
      have zero := loc.deriv_eq_zero
      change deriv (fun z : ℝ => (v + a * y) * z / (z + y) - z) x=0 at zero
      have d := der.deriv
      change deriv (fun z : ℝ => (v + a * y) * z / (z + y) - z) x=_ at d
      rw [d] at zero; field_simp [(add_pos xp yp).ne'] at zero; nlinarith only [zero]
    · intro eq z nz; have zero : C=0 := sub_eq_zero.mpr eq; have d := gap z nz; rw [zero] at d
      by_contra no; have g := mul_pos (sub_pos.mpr (lt_of_not_ge no))
        (mul_pos (add_pos_of_nonneg_of_pos nz yp) (add_pos xp yp))
      nlinarith only [d, g, mul_nonneg (sq_nonneg (z - x)) (add_pos xp yp).le]
  have rule t (tp : 0<t) a b : ok t a b ↔ t ∈ Set.Icc L H ∧ a=A t ∧ b=B t := by
    have x := mul_pos pp tp; have y := mul_pos qp tp
    have e : p * t + q * t=t := by linear_combination t * norm
    have step s z (pos : 0<s) (small : s<1) (k : ℝ) :
        (k ∈ Set.Icc 0 1 ∧ (z + k * (s * t)) * (s * t)=t ^ 2) ↔
          z * s≤t ∧ t≤z * s / (1 - s ^ 2) ∧ k=(t - z * s) / (s ^ 2 * t) := by
      have den : 0<1 - s ^ 2 := by
        nlinarith only [mul_pos (sub_pos.mpr small) (show 0<1 + s by linarith)]
      have eq : (z + k * (s * t)) * (s * t)=t ^ 2 ↔ k * (s ^ 2 * t)=t - z * s := by
        constructor <;> intro h
        · apply (mul_left_inj' tp.ne').mp; nlinarith only [h]
        · nlinarith only [congrArg (fun y : ℝ => y * t) h]
      have dpos := mul_pos (sq_pos_of_pos pos) tp
      rw [eq, le_div_iff₀ den, eq_div_iff dpos.ne']; constructor
      · rintro ⟨lim, h⟩; exact ⟨by nlinarith only [h, mul_nonneg lim.1 dpos.le],
          by nlinarith only [h, mul_nonneg (sub_nonneg.mpr lim.2) dpos.le], h⟩
      · rintro ⟨lo, hi, h⟩; refine ⟨⟨?_, ?_⟩, h⟩
        · exact nonneg_of_mul_nonneg_left (by linarith only [h, lo]) dpos
        · apply (mul_le_mul_iff_of_pos_right dpos).mp; nlinarith only [h, hi]
    dsimp only [ok]; rw [best _ _ _ _ x y, best _ _ _ _ y x, e, add_comm (q * t) (p * t), e]
    have a0 := step q v qp (by linarith only [norm, pp]) a; have b0 := step p w pp share.2 b
    change (_ ∧ _ ∧ _ ∧ _) ↔ (max (v * q) (w * p)≤t ∧ t≤min _ _) ∧ _ ∧ _
    rw [max_le_iff, le_min_iff]; dsimp only [A, B]; tauto
  refine ⟨rule, ?_⟩; intro feasible
  have atL := (rule L positive (A L) (B L)).2 ⟨⟨le_rfl, feasible⟩, rfl, rfl⟩
  refine ⟨atL, ?_⟩; intro t tp a b good; have lo := ((rule _ tp a b).1 good).1.1
  have affine z (pz : 0<z) : bill z=(p / q + q / p) * z - (p * v + q * w) := by
    dsimp [bill, A, B]; field_simp [pp.ne', qp.ne', pz.ne']; ring
  have diff : bill t - bill L=(p / q + q / p) * (t - L) := by
    rw [affine _ tp, affine _ positive]; ring
  have slope := add_pos (div_pos pp qp) (div_pos qp pp)
  refine ⟨diff, by linarith only [diff, mul_nonneg slope.le (sub_nonneg.mpr lo)], ?_, ?_⟩
  · intro eq; by_contra ne; have g := mul_pos slope (sub_pos.mpr (lt_of_le_of_ne lo (Ne.symm ne)))
    linarith only [g, eq, diff]
  · rintro rfl; rfl

end MathlibExt.GameTheory.LosingTicketOdds
