/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# An anonymous peak in a three-trial count survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan considers repeated random trials. Here the observables are extrema of
two count probabilities along a shared odds scale.
-/

@[expose] public section
namespace MathlibExt.Probability.FoldedThreeOddsPeakHeight

/-- **One-hit and two-hit probabilities in reciprocal peak coordinates.**
For positive scale $t$, the four count weights are $1,At,Bt^2,vt^3$,
normalized by their sum. For three independent trials $A,B,v$ are the
sum, pair sum and product of the base odds. The peak equations at $u,1/u$
set $A=v/u^2-2u$ and $B=1/u^2-2vu$. Only models with positive weights
are used below; the algebra also applies without requiring real-rootedness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan discusses independent repetitions. Here one varies their odds
simultaneously and compares the two intermediate count classes. -/
noncomputable def counts (u v t : ℝ) : ℝ × ℝ :=
  let a := v / u^2 - 2*u
  let b := 1 / u^2 - 2*v*u
  let d := 1 + a*t + b*t^2 + v*t^3
  (a*t/d, b*t^2/d)

private theorem swapped (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    (counts u v t⁻¹).2 = (counts u v⁻¹ t).1 := by
  unfold counts; field_simp [hu.ne',hv.ne',ht.ne']; ring

private theorem best (u v : ℝ) (pu : 0 < u) (pv : 0 < v)
    (lo : 2 * u ^ 3 < v) (hi : 2 * v * u ^ 3 < 1) (t : ℝ) (pt : 0 < t) (diff : t ≠ u) :
    (counts u v t).1 < (counts u v u).1 := by
  let a := v/u^2-2*u; let b := 1/u^2-2*v*u
  have a0 : 0 < a := by
    apply sub_pos.mpr; apply (lt_div_iff₀ (sq_pos_of_pos pu)).mpr; linarith only [lo]
  have b0 : 0 < b := by
    apply sub_pos.mpr; apply (lt_div_iff₀ (sq_pos_of_pos pu)).mpr; linarith only [hi]
  have root : b*u^2+2*v*u^3=1 := by dsimp [b]; field_simp [pu.ne']; ring
  let d := fun z : ℝ ↦ 1+a*z+b*z^2+v*z^3
  have posD z (hz : 0 < z) : 0 < d z := by dsimp [d]; positivity
  change a*t/d t < a*u/d u; apply (div_lt_div_iff₀ (posD t pt) (posD u pu)).mpr
  have id : a*u*d t-a*t*d u=a*(u-t)^2*(b*u+v*u*(2*u+t)) := by
    dsimp [d]; linear_combination a*(t-u)*root
  have ps : 0 < (u-t)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr diff.symm)
  linarith only [id,mul_pos (mul_pos a0 ps) (by positivity : 0 < b*u+v*u*(2*u+t))]

/-- **Forgetting which count peaked leaves exactly the reciprocal product ambiguity.**
Fix $0<u<1$ and compare two positive product coefficients $v,w$ for which
the two lower coefficients in the displayed count model are positive. For
each model the one-hit peak is strict at $u$ and the two-hit peak is strict
at $1/u$, among all positive tilts. Their larger heights agree exactly when
$v=w$ or $vw=1$. Replacing the product by its inverse reverses the count
profile at reciprocal tilts; the result identifies coefficients, not named
individual trials. Equal peak heights within a model occur exactly at $v=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan treats repeated trials. The anonymous extremum inverse uses two fixed
reciprocal peak positions rather than a labelled count histogram. -/
theorem folded (u v w : ℝ) (unit : 0 < u ∧ u < 1) (pv : 0 < v) (pw : 0 < w)
    (live : 2 * u ^ 3 < v ∧ 2 * v * u ^ 3 < 1) (rival : 2 * u ^ 3 < w ∧ 2 * w * u ^ 3 < 1) :
    let first := fun z ↦ (counts u z u).1
    let second := fun z ↦ (counts u z u⁻¹).2
    (∀ t > 0,t ≠ u → (counts u v t).1 < first v) ∧
      (∀ t > 0,t ≠ u⁻¹ → (counts u v t).2 < second v) ∧
      (first v = second v ↔ v = 1) ∧
      (max (first v) (second v) = max (first w) (second w) ↔ v=w ∨ v*w=1) := by
  intro first second; let ok := fun z : ℝ ↦ 0<z ∧ 2*u^3<z ∧ 2*z*u^3<1
  have ov : ok v := ⟨pv,live⟩; have ow : ok w := ⟨pw,rival⟩
  have rev z (h : ok z) : ok z⁻¹ := by
    refine ⟨inv_pos.mpr h.1,?_,?_⟩
    · rw [←one_div]; apply (lt_div_iff₀ h.1).mpr; linarith only [h.2.2]
    · have e := (div_lt_one h.1).mpr h.2.1; convert e using 1; ring
  have flip z (h : ok z) : second z = first z⁻¹ := swapped u z u unit.1 h.1 unit.1
  let d := fun z : ℝ ↦ 2*u+z-2*u^3-z*u^4
  have dd z (h : ok z) : 0<d z := by
    dsimp [d]
    nlinarith only [h.2.1,mul_pos unit.1 (sub_pos.mpr h.2.2),mul_pos (pow_pos unit.1 4) h.1]
  have ratio z (h : ok z) : first z=(z-2*u^3)/d z := by
    dsimp [first,counts,d]; field_simp [unit.1.ne']; ring
  have increasing {x y : ℝ} (ox : ok x) (oy : ok y) (lt : x<y) : first x<first y := by
    rw [ratio x ox,ratio y oy]; apply (div_lt_div_iff₀ (dd x ox) (dd y oy)).mpr
    dsimp [d]; have p := pow_lt_one₀ unit.1.le unit.2 (by decide : 6≠0)
    nlinarith only [mul_pos (mul_pos unit.1 (sub_pos.mpr p)) (sub_pos.mpr lt)]
  have inject {x y : ℝ} (hx : ok x) (hy : ok y) (eq : first x=first y) : x=y := by
    rcases lt_trichotomy x y with lt|eq'|lt
    · exact ((increasing hx hy lt).ne eq).elim
    · exact eq'
    · exact ((increasing hy hx lt).ne eq.symm).elim
  refine ⟨best u v unit.1 pv live.1 live.2,?_,?_,?_⟩
  · intro t pt ne; rw [←inv_inv t,swapped u v t⁻¹ unit.1 pv (inv_pos.mpr pt),flip v ov]
    exact best _ _ unit.1 (rev v ov).1 (rev v ov).2.1 (rev v ov).2.2 _ (inv_pos.mpr pt)
      (fun e ↦ ne (by rw [←e,inv_inv]))
  · rw [flip v ov]; constructor
    · intro h; have e := inject ov (rev v ov) h
      have prod : v*v=1 := by calc v*v=v*v⁻¹ := congrArg (v*·) e
                                   _=1 := mul_inv_cancel₀ pv.ne'
      nlinarith only [prod,pv]
    · rintro rfl; norm_num
  · rw [flip v ov,flip w ow]; constructor
    · intro h; rcases le_total (first v) (first v⁻¹) with a|a <;>
        rcases le_total (first w) (first w⁻¹) with b|b <;>
        simp only [max_eq_left,max_eq_right,a,b] at h
      all_goals first
        | left; exact inject ov ow h
        | left; exact inv_inj.mp (inject (rev v ov) (rev w ow) h)
        | right; rw [inject ov (rev w ow) h]; exact inv_mul_cancel₀ pw.ne'
        | right; rw [←inject (rev v ov) ow h]; exact mul_inv_cancel₀ pv.ne'
    · rintro (rfl|h)
      · rfl
      · have e : v=w⁻¹ := by apply mul_right_cancel₀ pw.ne'; simpa [pw.ne'] using h
        rw [e,inv_inv,max_comm]

end MathlibExt.Probability.FoldedThreeOddsPeakHeight
