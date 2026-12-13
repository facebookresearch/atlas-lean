/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Regularizing exaggerated filings in a midpoint negotiation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NegotiatingFilingPenalties

/-- **A party's loss from exaggerating its scheduling position.** Ideal dates are
zero and two. Each party may file any nonnegative distance outward from its ideal;
they meet at the midpoint. Given own exaggeration $x$ and rival exaggeration $y$,
the squared distance from the party's ideal is $(2+y-x)^2/4$. Filing also costs
$c x+k x^2/2$. Each party minimizes its own loss, with no bound on its filing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
payoffs. The midpoint procedure and outward filing charges are specified here. -/
def loss (c k x y : ℝ) := ((2 + y - x) / 2) ^ 2 + c * x + k * x ^ 2 / 2

/-- **Vanishing filing penalties select a compromise even as both filings diverge.**
Suppose $0≤c<1$. A common linear filing cost alone yields no equilibrium. For every
positive scale $e$ put curvature $er$ on the earlier party and $e(1-r)$ on the
later party, with $0<r<1$. The unique equilibrium filings have distances equal to
$(2-2c)(1+e(1-r))$ and $(2-2c)(1+er)$ divided by $e(1+2er(1-r))$, respectively.
As the scale tends to zero both distances grow without bound, each being at least
$(2-2c)/(e(1+e))$. Yet the meeting date differs from $c+(2-2c)r$ by at most $e$.
Varying the fixed ratio therefore selects every date strictly between $c$ and $2-c$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
unilateral comparison. The selection and filing growth estimates are derived here. -/
theorem selection (c r : ℝ) (fee : c ∈ Set.Ico 0 1) (ratio : r ∈ Set.Ioo 0 1) :
    let eq := fun k l x y : ℝ => 0≤x ∧ 0≤y ∧
      (∀ z≥0, loss c k x y≤loss c k z y) ∧ ∀ z≥0, loss c l y x≤loss c l z x
    let d := 2 - 2 * c; let m := c + d * r
    (¬∃ x y, eq 0 0 x y) ∧ ∀ e>0, let D := 1 + 2 * e * r * (1 - r)
      let A := d * (1 + e * (1 - r)) / (e * D); let B := d * (1 + e * r) / (e * D)
      (∀ x y, eq (e * r) (e * (1 - r)) x y ↔ x=A ∧ y=B) ∧
        d / (e * (1 + e))≤min A B ∧ |(2 + B - A) / 2 - m|≤e := by
  intro eq d m; have dp : 0<d := by dsimp [d]; linarith only [fee.2]
  have cand k y (kn : 0≤k) (yn : 0≤y) :
      let u := (d + y) / (1 + 2 * k)
      (∀ x, (∀ z≥0, loss c k x y≤loss c k z y) ↔ x=u) := by
    intro u x; have den : 0<1 + 2 * k := by linarith
    have root : u * (1 + 2 * k)=d + y := div_mul_cancel₀ _ den.ne'
    have up : 0<u := div_pos (add_pos_of_pos_of_nonneg dp yn) den
    have gap z : loss c k z y - loss c k u y=(1 + 2 * k) * (z - u) ^ 2 / 4 := by
      dsimp [loss, d] at root ⊢; linear_combination (z - u) / 2 * root
    constructor
    · intro h; by_contra no; have b := h u up.le; have g := gap x
      linarith only [b, g, mul_pos den (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
    · rintro rfl z _; linarith only [gap z, mul_nonneg den.le (sq_nonneg (z - u))]
  constructor
  · rintro ⟨x, y, _, yn, p, q⟩; have xn := (cand 0 y le_rfl yn x).1 p
    have nx : 0≤x := by rw [xn]; positivity
    have yy := (cand 0 x le_rfl nx y).1 q; norm_num at xn yy; linarith only [dp, xn, yy]
  · intro e ep D A B; have rp := ratio.1; have sp := sub_pos.mpr ratio.2
    have pos : 0<D := by dsimp [D]; positivity
    have E := mul_pos ep pos; have kp := mul_pos ep rp; have lp := mul_pos ep sp
    have ap : 0<A := div_pos (mul_pos dp (by positivity)) E
    have bp : 0<B := div_pos (mul_pos dp (by positivity)) E
    have first : A * (1 + 2 * (e * r))=d + B := by
      dsimp [A, B, D]; field_simp [ep.ne', pos.ne']; ring
    have second : B * (1 + 2 * (e * (1 - r)))=d + A := by
      dsimp [A, B, D]; field_simp [ep.ne', pos.ne']; ring
    have kp1 : 0<1 + 2 * (e * r) := by linarith only [kp]
    have lp1 : 0<1 + 2 * (e * (1 - r)) := by linarith only [lp]
    refine ⟨?_, ?_, ?_⟩
    · intro x y; constructor
      · rintro ⟨xn, yn, h, j⟩
        have hx := (eq_div_iff kp1.ne').1 ((cand _ _ kp.le yn x).1 h)
        have hy := (eq_div_iff lp1.ne').1 ((cand _ _ lp.le xn y).1 j)
        have z : (x - A) * (2 * e * D)=0 := by
          dsimp [D]; linear_combination (1 + 2 * (e * (1 - r))) * (hx - first) + (hy - second)
        have same := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))
        refine ⟨same, ?_⟩; rw [same] at hx; linarith only [hx, first]
      · rintro ⟨rfl, rfl⟩; exact ⟨ap.le, bp.le,
          (cand _ _ kp.le bp.le A).2 ((eq_div_iff kp1.ne').2 first),
          (cand _ _ lp.le ap.le B).2 ((eq_div_iff lp1.ne').2 second)⟩
    · have bounded : D≤1 + e := by
        dsimp [D]; nlinarith only [mul_nonneg ep.le (sq_nonneg (2 * r - 1)), ep]
      have hv : 0<1 + e := by positivity
      have base : d / (e * (1 + e))≤d / (e * D) := by
        apply div_le_div_of_nonneg_left dp.le E; exact mul_le_mul_of_nonneg_left bounded ep.le
      apply le_min <;> apply le_trans base <;> apply (div_le_div_iff_of_pos_right E).2
      · nlinarith only [mul_pos dp lp]
      · nlinarith only [mul_pos dp kp]
    · let x := (2 + B - A) / 2
      have shift : (x - m) * D=(1 - m) * (D - 1) := by
        dsimp [x, m]; have ha := div_mul_cancel₀ (d * (1 + e * (1 - r))) E.ne'
        have hb := div_mul_cancel₀ (d * (1 + e * r)) E.ne'
        change A * (e * D)=_ at ha; change B * (e * D)=_ at hb
        apply (mul_left_inj' ep.ne').mp; dsimp [D, d] at *; linear_combination (hb - ha) / 2
      have mass : 0≤D - 1 := by dsimp [D]; nlinarith only [mul_pos kp sp]
      have cap : D - 1≤e := by
        dsimp [D]; nlinarith only [mul_nonneg ep.le (sq_nonneg (2 * r - 1)), ep]
      have ml : 0≤m := by dsimp [m]; linarith only [fee.1, mul_pos dp rp]
      have mh : m≤2 := by dsimp [m, d]; dsimp [d] at dp; nlinarith only [fee.1, mul_pos dp sp]
      change |x - m|≤e; apply abs_le.mpr; constructor
      · by_contra bad; have z := mul_lt_mul_of_pos_right (lt_of_not_ge bad) pos
        nlinarith only [shift, z, mul_nonneg (show 0≤2 - m by linarith) mass,
          mul_nonneg ep.le mass, cap]
      · by_contra bad; have z := mul_lt_mul_of_pos_right (lt_of_not_ge bad) pos
        nlinarith only [shift, z, mul_nonneg ml mass, mul_nonneg ep.le mass, cap]

end MathlibExt.GameTheory.NegotiatingFilingPenalties
