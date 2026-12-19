/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Two separated correlation bands force a negative newest-lag weight in robust prediction.**
A centered unit-variance signal has lag-one correlation $t$ and lag-two correlation $t^2$.
Predict the next value by weighting the newest two readings by $a,b$, respectively. The
unknown correlation lies in $[-1,-s]\cup[r,1]$ with $0<s<r<1$. The unique least-worst
predictor has $a<0<b<1$. Its worst risk is reached just at $-s$ and $r$, although either
band can contain larger absolute correlations. No other pair of coefficients keeps the
risk below this common endpoint ceiling over both bands.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.26, p. 467, poses a channel with Gauss–Markov noise.
Proved here: the robust two-lag prediction rule under the specified two-band uncertainty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_band_predictor_sign_reversal (s r : ℝ) (sp : 0 < s) (sr : s < r) (ru : r < 1) :
    let U := Icc (-1:ℝ) (-s) ∪ Icc r 1
    let R := fun a b t : ℝ => 1+a^2+b^2+2*a*b*t-2*a*t-2*b*t^2
    ∃ a b : ℝ,a<0 ∧ b∈Ioo (0:ℝ) 1 ∧ R a b (-s)=R a b r ∧
      (∀ t∈U,R a b t=R a b r ↔ t= -s ∨ t=r) ∧
      ∀ x y : ℝ,(∀ t∈U,R x y t≤R a b r) ↔ x=a ∧ y=b := by
  intro U R; have rp := sp.trans sr; have su := sr.trans ru
  let B := fun m : ℝ => ((m+s)*(r-m))/(1-m^2)
  let G := fun m : ℝ => m*(1-B m)^2+(r-s)*B m
  have dn m (h : m∈Icc (-s) 0) : 0<1-m^2 := by
    have lo := h.1; have hi := h.2
    nlinarith only [mul_pos (by linarith only [lo,su] : 0<1+m) (by linarith only [hi] : 0<1-m)]
  have c : ContinuousOn G (Icc (-s) 0) := by
    intro m hm; have d := (dn m hm).ne'; dsimp only [G,B]; apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have g₀ : G (-s)<0 := by simpa [G,B] using sp
  have g₁ : 0<G 0 := by dsimp [G,B]; nlinarith only [mul_pos (sub_pos.mpr sr) (mul_pos sp rp)]
  obtain ⟨m,mi,hit⟩ := intermediate_value_Icc (neg_nonpos.mpr sp.le) c ⟨g₀.le,g₁.le⟩
  have ml : -s<m := lt_of_le_of_ne mi.1 (by rintro rfl; linarith only [hit,g₀])
  have mh : m<0 := lt_of_le_of_ne mi.2 (by rintro rfl; linarith only [hit,g₁])
  let b := B m; let a := m*(1-b)
  have bp : 0<b := div_pos (mul_pos (by linarith only [ml]) (by linarith only [mh,rp])) (dn m mi)
  have e : b*(1-m^2)=(m+s)*(r-m) := div_mul_cancel₀ _ (dn m mi).ne'
  have bu : b<1 := by
    apply (div_lt_one (dn m mi)).mpr
    nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr sr) mh,mul_lt_mul_of_pos_left ru sp,su]
  have eq : a*(b-1)=b*(r-s) := by
    change m*(1-b)^2+(r-s)*b=0 at hit; dsimp only [a]; linear_combination -hit
  have diff t : R a b t-R a b r= -2*b*(t+s)*(t-r) := by
    dsimp only [R]; linear_combination 2*(t-r)*eq
  have worst t (ht : t∈U) : R a b t≤R a b r := by
    have d := diff t; rcases ht with ht|ht
    · have l : t+s≤0 := by linarith only [ht.2]
      have u : t-r≤0 := by linarith only [ht.2,sr,sp]
      nlinarith only [d,mul_nonneg bp.le (mul_nonneg_of_nonpos_of_nonpos l u)]
    · have l : 0≤t+s := by linarith only [ht.1,rp,sp]
      nlinarith only [d,mul_nonneg bp.le (mul_nonneg l (sub_nonneg.mpr ht.1))]
  have same : R a b (-s)=R a b r := by linarith only [diff (-s)]
  refine ⟨a,b,mul_neg_of_neg_of_pos mh (sub_pos.mpr bu),⟨bp,bu⟩,same,?_,?_⟩
  · intro t _; constructor
    · intro v; have z := diff t; rw [v,sub_self] at z
      rcases mul_eq_zero.mp z.symm with h|h
      · left; rcases mul_eq_zero.mp h with h|h <;> linarith only [h,bp]
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl|rfl)
      · exact same
      · rfl
  · intro x y; constructor
    · intro h
      let w := (r-m)/(r+s); have den := add_pos rp sp
      have wp : 0<w := div_pos (by linarith only [mh,rp]) den
      have wu : w<1 := (div_lt_one den).mpr (by linarith only [ml])
      have we : w*(r+s)=r-m := div_mul_cancel₀ _ den.ne'
      have mix A C : w*R A C (-s)+(1-w)*R A C r=
          1+A^2+C^2+2*A*C*m-2*A*m-2*C*((r-s)*m+r*s) := by
        dsimp only [R]; linear_combination (-2*A*C+2*A+2*C*(r-s))*we
      let Q := fun A C : ℝ => w*R A C (-s)+(1-w)*R A C r
      have gap : Q x y-Q a b=(x-a+m*(y-b))^2+(1-m^2)*(y-b)^2 := by
        dsimp only [Q]; rw [mix,mix]; dsimp only [a]; linear_combination 2*(y-b)*e
      have h₀ := h (-s) (Or.inl ⟨by linarith,le_rfl⟩); have h₁ := h r (Or.inr ⟨le_rfl,ru.le⟩)
      have le : Q x y≤Q a b := by dsimp only [Q]; rw [same]; gcongr
      have d := dn m mi
      have ys : y=b := by by_contra! z; nlinarith only [le,gap,sq_nonneg (x-a+m*(y-b)),
                                mul_pos d (sq_pos_of_ne_zero (sub_ne_zero.mpr z))]
      subst y; simp only [sub_self,mul_zero,add_zero,zero_pow (by decide : 2≠0)] at gap
      have zero : (x-a)^2=0 := le_antisymm (by linarith only [le,gap]) (sq_nonneg _)
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp zero),rfl⟩
    · rintro ⟨rfl,rfl⟩; exact worst

end InformationTheory
