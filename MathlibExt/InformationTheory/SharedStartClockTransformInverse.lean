/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Three discounted readings separate exponential clock rates from a shared start delay.**
Two independent exponential clocks with rates $a,b>0$ start after the same independent
nonnegative delay. At a fixed discount $s>0$ record reciprocal Laplace transforms $u,v$
for the two completion times and $w$ for the earlier completion. Necessarily $w<u,v$.
In that regime set $z=w-\sqrt{(u-w)(v-w)}$. Exactly the data with $z\ge1$ are feasible.
The transform of the delay is $1/z$; the rates are $sz/(u-z)$ and $sz/(v-z)$. A constant
delay realizes every feasible triple. A single discount does not identify the full delay law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses a testing problem for exponential laws.
Proved here: the one-discount shared-delay inverse using both clocks and their minimum.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_start_clock_transform_inverse (s u v w : ℝ) (sp : 0 < s) (wu : w < u)
    (wv : w < v) :
    let z := w-sqrt ((u-w)*(v-w)); let A := s*z/(u-z); let B := s*z/(v-z)
    let F := fun x r : ℝ => x*(1+s/r)
    let fit := fun x a b : ℝ => 1≤x ∧ 0<a ∧ 0<b ∧ F x a=u ∧ F x b=v ∧ F x (a+b)=w
    (∀ x a b,fit x a b ↔ 1≤z ∧ x=z ∧ a=A ∧ b=B) ∧
      ((∃ x a b,fit x a b) ↔ 1≤z) ∧ (1≤z → ∃ t≥0,exp (-s*t)=1/z) := by
  intro z A B F fit
  have prod := mul_pos (sub_pos.mpr wu) (sub_pos.mpr wv)
  have pr := sqrt_pos.mpr prod; have sq := sq_sqrt prod.le
  have zw : z<w := by dsimp only [z]; linarith only [pr]
  have du := sub_pos.mpr (zw.trans wu); have dv := sub_pos.mpr (zw.trans wv)
  have eq : (w-z)^2=(u-w)*(v-w) := by dsimp only [z]; rw [sub_sub_cancel]; exact sq
  have back (hz : 1≤z) : fit z A B := by
    have zp := zero_lt_one.trans_le hz; have k := mul_pos sp zp
    have ap : 0<A := div_pos k du; have bp : 0<B := div_pos k dv
    refine ⟨hz,ap,bp,?_,?_,?_⟩
    · dsimp only [F,A]; field_simp; ring
    · dsimp only [F,B]; field_simp; ring
    · have a : A*(u-z)=s*z := div_mul_cancel₀ _ du.ne'
      have b : B*(v-z)=s*z := div_mul_cancel₀ _ dv.ne'
      have form : (w-z)*(u+v-2*z)=(u-z)*(v-z) := by linarith only [eq]
      have sum : A+B=s*z*(u+v-2*z)/((u-z)*(v-z)) := by dsimp only [A,B]; field_simp; ring
      have den := add_pos ap bp
      have scale : (A+B)*(w-z)=s*z := by
        rw [sum]; calc
          _ = s*z*((w-z)*(u+v-2*z))/((u-z)*(v-z)) := by ring
          _ = _ := by rw [form]; field_simp
      have one : z*s/(A+B)=w-z := (div_eq_iff den.ne').mpr (by linarith only [scale])
      dsimp only [F]; rw [show z*(1+s/(A+B))=z+z*s/(A+B) by ring,one]; ring
  have law x a b : fit x a b ↔ 1≤z ∧ x=z ∧ a=A ∧ b=B := by
    constructor
    · rintro ⟨xp,ap,bp,fa,fb,fc⟩; have xx := zero_lt_one.trans_le xp
      have dl : w-x=s*x/(a+b) := by rw [←fc]; dsimp only [F]; ring
      have sc : (w-x)^2=(u-w)*(v-w) := by rw [←fa,←fb,←fc]; dsimp only [F]; field_simp; ring
      have pos : 0<w-x := dl ▸ div_pos (mul_pos sp xx) (add_pos ap bp)
      have rt := (sqrt_eq_iff_eq_sq prod.le pos.le).mpr sc.symm
      have xz : x=z := by dsimp only [z]; rw [rt]; ring
      subst x; dsimp only [F] at fa fb
      exact ⟨xp,rfl,(eq_div_iff du.ne').mpr (by field_simp [ap.ne'] at fa; linarith only [fa]),
        (eq_div_iff dv.ne').mpr (by field_simp [bp.ne'] at fb; linarith only [fb])⟩
    · rintro ⟨hz,rfl,rfl,rfl⟩; exact back hz
  refine ⟨law,⟨?_,fun hz => ⟨z,A,B,back hz⟩⟩,?_⟩
  · rintro ⟨x,a,b,h⟩; exact ((law x a b).mp h).1
  · intro hz; have zp := zero_lt_one.trans_le hz
    refine ⟨log z/s,div_nonneg (log_nonneg hz) sp.le,?_⟩
    rw [show -s*(log z/s)= -log z by field_simp,exp_neg,exp_log zp,one_div]

end InformationTheory
