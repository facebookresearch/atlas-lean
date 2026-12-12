/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A positive setup time selects one exposure for a Poisson hit bit.**
Use time units in which the nominal arrival rate is one. A fresh exposure of length $x>0$
reports only whether it contains any arrival and costs $x+d$, including setup $d>0$.
Fisher information about log rate per unit cost is $x^2/[(e^x-1)(x+d)]$. Its unique
maximum solves $(1-e^{-x})/x=(x+d)/(x+2d)$, strictly between zero and two. Increasing
setup time strictly increases this exposure: observing just the bit does not make very
long or arbitrarily short trials optimal.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, gives the count law at a fixed Poisson intensity.
Proved here: the information-per-time optimum of a binary detector with setup cost.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem setup_priced_poisson_bit_exposure (d : ℝ) (dp : 0 < d) :
    let L := fun x : ℝ => (1-exp (-x))/x
    let B := fun d x : ℝ => (x+d)/(x+2*d)
    let J := fun d x : ℝ => x^2/((exp x-1)*(x+d))
    let hit := fun (x t : ℝ) => 1-exp (-x*exp t)
    (∀ x>0,(deriv (hit x) 0)^2/(hit x 0*(1-hit x 0)*(x+d))=J d x) ∧
    ∃ q∈Ioo (0:ℝ) 2,L q=B d q ∧
      (∀ x>0,L x=B d x ↔ x=q) ∧ (∀ x>0,J d x≤J d q ∧ (J d x=J d q ↔ x=q)) ∧
      ∀ e>d,∀ y>0,L y=B e y → q<y := by
  intro L B J hit
  have score x (xp : 0<x) : (deriv (hit x) 0)^2/(hit x 0*(1-hit x 0)*(x+d))=J d x := by
    have dr : HasDerivAt (hit x) (x*exp (-x)) 0 := by
      convert ((((hasDerivAt_exp (0:ℝ)).const_mul (-x)).exp).const_sub 1) using 1; simp; ring
    rw [dr.deriv]; dsimp only [hit,J]; rw [exp_zero,mul_one,exp_neg]
    have e : 0<exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr xp)
    have rat : 1-(exp x)⁻¹=(exp x-1)/exp x := by field_simp
    rw [sub_sub_cancel,rat]; field_simp
  refine ⟨score,?_⟩
  have dl x (xp : 0<x) : HasDerivAt L ((exp (-x)*(1+x)-1)/x^2) x := by
    convert (((((hasDerivAt_id x).neg.exp).const_sub 1)).div (hasDerivAt_id x) xp.ne') using 1 <;>
      first | rfl | simp; ring
  have dec : StrictAntiOn L (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (dl x hx).continuousAt.continuousWithinAt) (by
      rw [interior_Ioi]; intro x hx; rw [(dl x hx).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx)
      rw [exp_neg,inv_mul_eq_div,sub_neg,div_lt_one (exp_pos _)]
      linarith only [add_one_lt_exp (ne_of_gt hx)])
  have inc (c : ℝ) (cp : 0<c) x y (xp : 0<x) (xy : x<y) : B c x<B c y := by
    dsimp only [B]; have yp := xp.trans xy; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos cp (sub_pos.mpr xy)]
  let u := min (1/2:ℝ) (d/2); have up : 0<u := lt_min (by norm_num) (by positivity)
  have us : u≤1/2 := min_le_left _ _
  have ud : u<d := (min_le_right _ _).trans_lt (by linarith only [dp])
  have start : B d u<L u := by
    have be : B d u<2/3 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [ud])
    have lo : 1/(1+u)<L u := by
      dsimp only [L]; rw [exp_neg,div_lt_div_iff₀ (by positivity) up]
      have ex := add_one_lt_exp up.ne'
      field_simp [exp_pos u |>.ne']; linarith only [ex]
    exact be.trans ((by
      apply (le_div_iff₀ (by positivity)).mpr; linarith only [us] : (2/3:ℝ)≤1/(1+u)).trans_lt lo)
  have finish : L 2<B d 2 := by
    have one : L 2<1/2 := by dsimp only [L]; linarith only [exp_pos (-(2:ℝ))]
    exact one.trans ((lt_div_iff₀ (by positivity)).mpr (by ring_nf; norm_num))
  let F := fun x => L x-B d x
  have cnt x (xp : 0<x) : ContinuousAt F x := (dl _ xp).continuousAt.sub
     (by dsimp only [B]; fun_prop (disch := positivity))
  have un : u≤2 := by linarith only [us]
  obtain ⟨q,hq,z⟩ := intermediate_value_Icc' un
    (fun x hx => (cnt x (up.trans_le hx.1)).continuousWithinAt)
    (show (0:ℝ)∈Icc (F 2) (F u) from ⟨sub_nonpos.mpr finish.le,sub_nonneg.mpr start.le⟩)
  have qp := up.trans_le hq.1; have eq : L q=B d q := sub_eq_zero.mp z
  have qt := lt_of_le_of_ne hq.2 (fun e => by rw [e] at eq; exact finish.ne eq)
  have left x (xp : 0<x) (xq : x<q) : B d x<L x := (inc _ dp _ _ xp xq).trans (eq ▸ dec xp qp xq)
  have right x (qx : q<x) : L x<B d x := (dec qp (qp.trans qx) qx).trans (eq ▸ inc _ dp _ _ qp qx)
  have dj x (xp : 0<x) : HasDerivAt (J d)
      (x^2*(x+2*d)*exp x*(L x-B d x)/(((exp x-1)*(x+d))^2)) x := by
    have ex : 0<exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr xp)
    have der := (((hasDerivAt_id x).pow 2).div
      (((hasDerivAt_exp x).sub_const 1).mul ((hasDerivAt_id x).add_const d))
      (mul_pos ex (add_pos xp dp)).ne')
    convert der using 1 <;> first | rfl | (
      simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one, pow_one, mul_one,
        Pi.mul_apply, Pi.pow_apply]
      dsimp only [L,B]; rw [exp_neg]; field_simp; ring)
  have sig x (xp : 0<x) : 0<x^2*(x+2*d)*exp x/(((exp x-1)*(x+d))^2) := by
    have ex := sub_pos.mpr (one_lt_exp_iff.mpr xp); positivity
  have dv x (xp : 0<x) : deriv (J d) x=x^2*(x+2*d)*exp x/(((exp x-1)*(x+d))^2)*(L x-B d x) := by
    rw [(dj _ xp).deriv]; ring
  have rise : StrictMonoOn (J d) (Ioc 0 q) := strictMonoOn_of_deriv_pos (convex_Ioc ..)
    (fun x hx => (dj _ hx.1).continuousAt.continuousWithinAt) (by
      rw [interior_Ioc]; intro x hx; rw [dv _ hx.1]
      exact mul_pos (sig _ hx.1) (sub_pos.mpr (left _ hx.1 hx.2)))
  have fall : StrictAntiOn (J d) (Ici q) := strictAntiOn_of_deriv_neg (convex_Ici ..)
    (fun x hx => (dj _ (qp.trans_le hx)).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro x hx; rw [dv _ (qp.trans hx)]
      exact mul_neg_of_pos_of_neg (sig _ (qp.trans hx)) (sub_neg.mpr (right _ hx)))
  refine ⟨q,⟨qp,qt⟩,eq,?_,?_,?_⟩
  · intro x xp; constructor
    · intro z; rcases lt_trichotomy x q with a|a|a
      · exact ((left _ xp a).ne z.symm).elim
      · exact a
      · exact ((right _ a).ne z).elim
    · rintro rfl; exact eq
  · intro x xp; rcases lt_trichotomy x q with a|a|a
    · have z := rise ⟨xp,a.le⟩ ⟨qp,le_rfl⟩ a; exact ⟨z.le,iff_of_false z.ne a.ne⟩
    · subst x; simp
    · have z := fall (show q∈Ici q from le_rfl) (show x∈Ici q from a.le) a
      exact ⟨z.le,iff_of_false z.ne a.ne'⟩
  · intro e de y yp ye; have ep := dp.trans de
    have b : B e y<B d y := by
      dsimp only [B]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_pos yp (sub_pos.mpr de)]
    rcases lt_trichotomy y q with a|a|a
    · linarith only [b,ye,left _ yp a]
    · subst y; linarith only [b,ye,eq]
    · exact a

end InformationTheory
