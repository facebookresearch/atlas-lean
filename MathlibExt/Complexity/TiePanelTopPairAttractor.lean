/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Topology

/-- **Repeated two-pair ties drive a three-label law toward equal shares on its leading pair.**
Draw four iid labels, discard all outcomes other than two pairs, and pick a tied label
uniformly. Iterate with the resulting law. Assume the bottom mass is positive and strictly below
the second mass. Relative to the second mass its ratio tends geometrically to zero;
the top ratio tends to one. Thus even a highly dominant initial label finishes at
one half, not one, while the other half belongs to the initially second label.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about the collision probability of
independent cube draws. The dynamics of iterated two-against-two tie selection on three labels
is proved here. -/
theorem tie_panel_top_pair_attractor (a b c : ℝ) (pc : 0 < c) (cb : c < b) (ba : b ≤ a) :
    let step := fun s : ℝ × ℝ × ℝ =>
      let A := s.1^2; let B := s.2.1^2; let C := s.2.2^2; let z := 2*(A*B+B*C+A*C)
      (A*(B+C)/z,B*(A+C)/z,C*(A+B)/z)
    let P := fun n : ℕ => step^[n] (a,b,c); let r := c/b; let q := 2*r/(1+r^2)
    (∀ n,(P n).2.2/(P n).2.1≤r*q^n) ∧
      Tendsto (fun n => (P n).1) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => (P n).2.1) atTop (𝓝 (1/2)) ∧ Tendsto (fun n => (P n).2.2) atTop (𝓝 0) := by
  intro step P r q; have pb := pc.trans cb; have pa := pb.trans_le ba
  have rp : 0<r := div_pos pc pb; have r1 : r<1 := (div_lt_one pb).mpr cb
  have qp : 0<q := div_pos (by linarith only [rp]) (by positivity)
  have q1 : q<1 := (div_lt_one (by positivity)).mpr (by
    nlinarith only [sq_pos_of_pos (sub_pos.mpr r1)])
  have upd n : P (n+1)=step (P n) := Function.iterate_succ_apply' ..
  have ok n : 0<(P n).2.2 ∧ (P n).2.2<(P n).2.1 ∧ (P n).2.1≤(P n).1 := by
    induction n with
    | zero => exact ⟨pc,cb,ba⟩
    | succ n ih =>
      rw [upd]; obtain ⟨u,v,w⟩ := ih
      let x := (P n).1; let y := (P n).2.1; let z := (P n).2.2
      have pz : 0<z := u; have py : 0<y := u.trans v; have px : 0<x := py.trans_le w
      let D := 2*(x^2*y^2+y^2*z^2+x^2*z^2); have pd : 0<D := by dsimp [D]; positivity
      refine ⟨div_pos (by positivity : 0<z^2*(x^2+y^2)) pd,(div_lt_div_iff_of_pos_right pd).mpr ?_,
        (div_le_div_iff_of_pos_right pd).mpr ?_⟩
      · have diff := sq_lt_sq' (by linarith only [py,pz]) v
        nlinarith only [mul_pos (sq_pos_of_pos px) (sub_pos.mpr diff)]
      · nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr (sq_le_sq₀ py.le px.le |>.mpr w))]
  let top := fun n => (P n).1/(P n).2.1; let bot := fun n => (P n).2.2/(P n).2.1
  have pos n : 0<(P n).2.1 := (ok n).1.trans (ok n).2.1
  have posL n : 0<bot n := div_pos (ok n).1 (pos n)
  have hi n : 1≤top n := (one_le_div (pos n)).mpr (ok n).2.2
  have lo n : bot n<1 := (div_lt_one (pos n)).mpr (ok n).2.1
  have ratios n : bot (n+1)=bot n^2*(top n^2+1)/(top n^2+bot n^2) ∧
      top (n+1)=top n^2*(1+bot n^2)/(top n^2+bot n^2) := by
    dsimp only [bot,top]; rw [upd]; dsimp only [step]; have := pos n; have := (ok n).1
    have := (pos n).trans_le (ok n).2.2; constructor <;> field_simp
  have upper n : bot (n+1)≤bot n*(2*bot n/(1+bot n^2)) := by
    rw [(ratios n).1]; have p : 0<top n^2+bot n^2 := by have := posL n; positivity
    have htop : 1≤top n^2 := by nlinarith only [hi n,sq_nonneg (top n-1)]
    have h := mul_nonneg (sub_nonneg.mpr htop)
      (show 0≤1-bot n^2 by nlinarith only [mul_pos (sub_pos.mpr (lo n)) (add_pos one_pos (posL n))])
    field_simp [p,show 0<1+bot n^2 by positivity]; nlinarith only [mul_nonneg (sq_nonneg (bot n)) h]
  have bound n : bot n≤r*q^n := by
    induction n with
    | zero => change r≤r*q^0; simp
    | succ n ih =>
      have z : q^n≤1 := pow_le_one₀ qp.le q1.le
      have l : bot n≤r := ih.trans (by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr z)])
      have m : 2*bot n/(1+bot n^2)≤q := by
        apply (div_le_div_iff₀ (by positivity : 0<1+bot n^2) (by positivity : 0<1+r^2)).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr l) (show 0≤1-r*bot n by
          nlinarith only [mul_lt_mul_of_pos_left (lo n) rp,r1])]
      rw [pow_succ,←mul_assoc]
      exact (upper n).trans ((mul_le_mul_of_nonneg_left m (posL _).le).trans
        (mul_le_mul_of_nonneg_right ih qp.le))
  have lim : Tendsto bot atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (posL n).le) bound
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).const_mul r
  have one : Tendsto top atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => 1+bot n^2) (by simpa using (tendsto_const_nhds.add (lim.pow 2)))
      (fun n => hi _) _
    intro n; change top (n+1)≤1+bot n^2; rw [(ratios n).2]
    apply (div_le_iff₀ (by have := posL n; positivity)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (bot n)) (show 0≤1+bot n^2 by positivity)]
  have total n : (P (n+1)).1+(P (n+1)).2.1+(P (n+1)).2.2=1 := by
    rw [upd]; dsimp only [step]; have := (ok n).1; have := pos n
    have := (pos n).trans_le (ok n).2.2
    field_simp; ring
  have mid : Tendsto (fun n => (P n).2.1) atTop (𝓝 (1/2)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have z : Tendsto (fun n => top n+1+bot n) atTop (𝓝 (1+1+0)) :=
      (one.add (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)).add lim
    have inv := (z.inv₀ (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have H n : (P (n+1)).2.1=(top (n+1)+1+bot (n+1))⁻¹ := by
      have den : 0<top (n+1)+1+bot (n+1) := by linarith only [hi (n+1),posL (n+1)]
      rw [←one_div]; apply (eq_div_iff den.ne').mpr
      have a : top (n+1)*(P (n+1)).2.1=(P (n+1)).1 := div_mul_cancel₀ _ (pos _).ne'
      have b : bot (n+1)*(P (n+1)).2.1=(P (n+1)).2.2 := div_mul_cancel₀ _ (pos _).ne'
      linear_combination a+b+total n
    simp_rw [H]
    change Tendsto (fun n => (top (n+1)+1+bot (n+1))⁻¹) atTop (𝓝 ((1+1+0:ℝ)⁻¹)) at inv
    convert inv using 1; norm_num
  have cancel n : top n*(P n).2.1=(P n).1 := div_mul_cancel₀ _ (pos n).ne'
  have last n : bot n*(P n).2.1=(P n).2.2 := div_mul_cancel₀ _ (pos n).ne'
  refine ⟨bound,?_,mid,?_⟩
  · simpa only [one_mul,cancel] using one.mul mid
  · simpa only [zero_mul,last] using lim.mul mid

end MathlibExt.Probability
