/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **One partial-area reading best separates two moment-matched double slope breaks.**
Two positive slope jumps of total size one occur at offsets $-a,v/a$ from their weighted
mean, with $a,v>0$. Their normalized masses are $v/(v+a^2)$ and $a^2/(v+a^2)$, so their
variance is $v$. Compare this response with the one having left distance $A>a$ and the same
mean, variance and total jump. The underlying affine trend is the same in both. At offset
$s$ read twice the accumulated area of the hinge response above that trend, starting before
both breaks. The unique most discriminating upper endpoint is $(v-aA)/(a+A)$, and its
absolute area difference is $v(A-a)/(A+a)$ in these doubled-area units. The endpoint may
lie on either side of the common mean.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses regression at a given design.
Proved here: the optimal partial-area contrast between two unresolved pairs of slope changes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem split_readout_double_knot_ambiguity (v a A : ℝ) (vp : 0 < v) (ap : 0 < a)
    (lt : a < A) :
    let R := fun b s : ℝ => (v*(max 0 (s+b))^2+(max 0 (b*s-v))^2)/(v+b^2)
    let t := (v-a*A)/(a+A); let M := v*(A-a)/(A+a)
    ∀ s : ℝ,|R A s-R a s|≤M ∧ (|R A s-R a s|=M ↔ s=t) := by
  intro R t M s; have Ap := ap.trans lt; have p := add_pos ap Ap
  have mpos : 0<M := div_pos (mul_pos vp (sub_pos.mpr lt)) (add_pos Ap ap)
  have eq : t*(a+A)=v-a*A := div_mul_cancel₀ _ p.ne'
  have tl : -a<t := by apply (lt_div_iff₀ p).mpr; nlinarith only [vp,sq_nonneg a]
  have tr : A*t<v := by
    apply (mul_lt_mul_iff_of_pos_right p).mp
    nlinarith only [eq,congrArg (fun x : ℝ => A*x) eq,mul_pos ap vp,mul_pos ap (sq_pos_of_pos Ap)]
  have mid b (bp : 0<b) (s : ℝ) (lo : -b≤s) (hi : b*s≤v) :
      R b s=v*(s+b)^2/(v+b^2) := by
    simp [R,max_eq_right (by linarith : 0≤s+b),max_eq_left (sub_nonpos.mpr hi)]
  have right b (bp : 0<b) (s : ℝ) (hi : v≤b*s) : R b s=s^2+v := by
    have sn : 0<s := pos_of_mul_pos_right (vp.trans_le hi) bp.le
    dsimp only [R]; rw [max_eq_right (add_pos sn bp).le,max_eq_right (sub_nonneg.mpr hi)]
    field_simp; ring
  have left b (bp : 0<b) (s : ℝ) (lo : s≤ -b) : R b s=0 := by
    have sn : s≤0 := lo.trans (neg_nonpos.mpr bp.le); simp [R,max_eq_left (by linarith : s+b≤0),
      max_eq_left (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le sn,vp] : b*s-v≤0)]
  have region (z : ℝ) (lo : -a≤z) (hi : A*z≤v) :
      0≤R A z-R a z ∧ M-(R A z-R a z)=
        v*(A^2-a^2)*(z-t)^2/((v+a^2)*(v+A^2)) := by
    have az : a*z≤v := by rcases le_total z 0 with h|h
                          · exact (mul_nonpos_of_nonneg_of_nonpos ap.le h).trans vp.le
                          · exact (mul_le_mul_of_nonneg_right lt.le h).trans hi
    rw [mid A Ap z (by linarith) hi,mid a ap z lo az]
    constructor
    · apply sub_nonneg.mpr; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := add_nonneg (mul_nonneg (sub_nonneg.mpr az) (by linarith : 0≤z+A))
        (mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0≤z+a))
      nlinarith only [mul_nonneg (mul_pos vp (sub_pos.mpr lt)).le h]
    · dsimp only [M,t]; field_simp; ring
  have peak := region t tl.le tr.le
  have strict (z : ℝ) (lo : -a≤z) (hi : A*z≤v) (ne : z≠t) : R A z-R a z<M := by
    have gap := (region z lo hi).2; have sq := sub_pos.mpr ((sq_lt_sq₀ ap.le Ap.le).mpr lt)
    have pos : 0<v*(A^2-a^2)*(z-t)^2/((v+a^2)*(v+A^2)) := by
      have h := sq_pos_of_ne_zero (sub_ne_zero.mpr ne); positivity
    linarith only [gap,pos]
  by_cases lo : s< -a
  · have neg := lo.trans (neg_neg_of_pos ap)
    have h := strict (-a) le_rfl (by nlinarith only [mul_pos Ap ap,vp]) tl.ne
    rw [left _ ap s lo.le]; rw [left _ ap (-a) le_rfl,sub_zero] at h; simp only [sub_zero]
    have le : R A s≤R A (-a) := by
      dsimp only [R]; have k := mul_nonpos_of_nonneg_of_nonpos Ap.le neg.le
      rw [max_eq_left (by linarith only [k,vp] : A*s-v≤0),
        max_eq_left (by nlinarith only [mul_pos Ap ap,vp] : A*(-a)-v≤0)]
      gcongr
    have n : 0≤R A s := by dsimp only [R]; positivity
    rw [abs_of_nonneg n]; exact ⟨le.trans h.le,by simp [(le.trans_lt h).ne,(lo.trans tl).ne]⟩
  · push Not at lo; by_cases hi : A*s≤v
    · rw [abs_of_nonneg (region s lo hi).1]; by_cases e : s=t
      · subst s; have hit : R A t-R a t=M := by
          have e := peak.2; rw [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_div] at e
          linarith only [e]
        simp [hit]
      · have h := strict s lo hi e; simp [h.le,h.ne,e]
    · push Not at hi; let b := v/A; have bn : 0<b := div_pos vp Ap
      have Ab : A*b=v := by dsimp only [b]; field_simp
      have sb : b<s := (div_lt_iff₀ Ap).mpr (by linarith only [hi])
      have tb : t<b := (lt_div_iff₀ Ap).mpr (by linarith only [tr])
      have remainder z (zr : b≤z) : R A z-R a z=(max 0 (v-a*z))^2/(v+a^2) := by
        rw [right A Ap z (by rw [←Ab]; gcongr)]; rcases le_total v (a*z) with l|l
        · rw [right a ap z l,max_eq_left (sub_nonpos.mpr l)]; simp
        · rw [mid a ap z (by linarith only [ap,bn,zr]) l,max_eq_right (sub_nonneg.mpr l)]
          field_simp; ring
      have h := strict b (by linarith only [ap,bn]) Ab.le tb.ne'; rw [remainder b le_rfl] at h
      rw [remainder s sb.le,abs_of_nonneg (by positivity)]
      have le : (max 0 (v-a*s))^2/(v+a^2)≤(max 0 (v-a*b))^2/(v+a^2) := by gcongr
      exact ⟨le.trans h.le,by simp [(le.trans_lt h).ne,(tb.trans sb).ne']⟩

end InformationTheory
