/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Absolute and squared repeat differences identify two unequal Laplace scales up to order.**
Take independent centered Laplace errors with positive scales $a,b$. Their unsigned magnitudes
are exponential, and their signs are independent fair bits. Half the time the absolute gap
uses the sum of the magnitudes; otherwise it uses their absolute difference. Its mean $m$
is thus the sum of the two scales minus the mean minimum magnitude. Write $s$ for half the
mean squared difference. The readings determine both scales up to swapping them. Their exact
range is $8m^2/9\le s<m^2$, with equality on the left precisely for equal scales.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential magnitudes).
Proved here: the repeat-difference scale inverse and its sharp feasibility interval.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_repeatability_scale_pair (m s : ℝ) (mp : 0 < m) :
    let M := fun a b : ℝ => a+b-(∫ t in Ioi (0:ℝ),exp (-t/a)*exp (-t/b))
    let H := fun a b : ℝ => a^2+b^2
    let S := m+sqrt (m^2-s); let G := sqrt (2*s-S^2)
    let A := (S-G)/2; let B := (S+G)/2
    let fits := fun a b : ℝ => 0<a ∧ 0<b ∧ M a b=m ∧ H a b=s
    (∀ x y : ℝ,0≤x → 0≤y → (|x-y|+|x+y|)/2=x+y-min x y ∧
      ((x-y)^2+(x+y)^2)/2=x^2+y^2) ∧ (∀ a>0,∀ b>0,M a b=a+b-a*b/(a+b)) ∧
      ((∃ a b,fits a b) ↔ 8*m^2/9≤s ∧ s<m^2) ∧
      (8*m^2/9≤s → s<m^2 → fits A B) ∧
      ∀ a b,fits a b → A=min a b ∧ B=max a b ∧ (s=8*m^2/9 ↔ a=b) := by
  intro M H S G A B fits
  have calcM a (ap : 0<a) b (bp : 0<b) : M a b=a+b-a*b/(a+b) := by
    dsimp only [M]; have row t : exp (-t/a)*exp (-t/b)=exp ((-(a+b)/(a*b))*t) := by
      rw [←exp_add]; congr 1; field_simp; ring
    simp_rw [row]; rw [integral_exp_mul_Ioi (a:= -(a+b)/(a*b))
      (div_neg_of_neg_of_pos (by linarith) (mul_pos ap bp))]; simp only [mul_zero,exp_zero]
    field_simp [(add_pos ap bp).ne']
  have fromFit a b (f : fits a b) : S=a+b ∧ G=|a-b| ∧ 8*m^2/9≤s ∧ s<m^2 ∧ (s=8*m^2/9 ↔ a=b) := by
    obtain ⟨ap,bp,e,z⟩ := f; change a^2+b^2=s at z; rw [calcM a ap b bp] at e
    have np := add_pos ap bp; have dif : 0<a+b-m := by linarith only [e,div_pos (mul_pos ap bp) np]
    have eq : m*(a+b)=a^2+a*b+b^2 := by field_simp at e; linarith only [e]
    have rad : m^2-s=(a+b-m)^2 := by nlinarith only [eq,z]
    have sum : S=a+b := by dsimp only [S]; rw [rad,sqrt_sq dif.le]; ring
    have d : G=|a-b| := by
      dsimp only [G]; rw [sum,show 2*s-(a+b)^2=(a-b)^2 by linarith only [z],
        sqrt_sq_eq_abs]
    have id : (9*s-8*m^2)*(a+b)^2=(a-b)^2*(a^2+4*a*b+b^2) := by
      rw [←z]; linear_combination -8*(m*(a+b)+(a^2+a*b+b^2))*eq
    have pos : 0<a^2+4*a*b+b^2 := by positivity
    have le := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos np)).mp
      (id ▸ mul_nonneg (sq_nonneg _) pos.le)
    refine ⟨sum,d,by linarith only [le],by nlinarith only [rad,sq_pos_of_pos dif],⟨?_,?_⟩⟩
    · intro same; rw [show 9*s-8*m^2=0 by linarith only [same],zero_mul] at id
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp id.symm).resolve_right pos.ne'))
    · rintro rfl; rw [sub_self,zero_pow (by decide : 2≠0),zero_mul] at id
      linarith only [(mul_eq_zero.mp id).resolve_right (pow_ne_zero 2 np.ne')]
  have build (lo : 8*m^2/9≤s) (hi : s<m^2) : fits A B := by
    let e := sqrt (m^2-s); have ep : 0<e := sqrt_pos.mpr (sub_pos.mpr hi)
    have ee : e^2=m^2-s := sq_sqrt (sub_nonneg.mpr hi.le)
    have es : e≤m/3 := by nlinarith only [lo,ee,ep,mp]
    have seq : S=m+e := rfl; have sp : 0<S := seq ▸ add_pos mp ep
    have nn : 0≤2*s-S^2 := by
      rw [seq]
      nlinarith only [ee,mul_nonneg (by linarith only [es] : 0≤m-3*e) (add_pos mp ep).le]
    have gg : G^2=2*s-S^2 := sq_sqrt nn; have gp : 0≤G := sqrt_nonneg _
    have less : G<S := by
      apply (sq_lt_sq₀ gp sp.le).mp; rw [gg,seq]
      nlinarith only [hi,ep,mp,mul_pos mp ep,sq_pos_of_pos ep]
    have ap : 0<A := by dsimp only [A]; linarith only [less]
    have bp : 0<B := by dsimp only [B]; linarith only [sp,gp]
    have add : A+B=S := by dsimp only [A,B]; ring
    refine ⟨ap,bp,?_,?_⟩
    · rw [calcM _ ap _ bp,add]; apply (sub_eq_iff_eq_add).mpr
      field_simp; dsimp only [A,B]; rw [seq] at gg ⊢; nlinarith only [ee,gg]
    · dsimp only [H,A,B]; nlinarith only [gg]
  refine ⟨?_,calcM,⟨?_,fun h => ⟨A,B,build h.1 h.2⟩⟩,build,?_⟩
  · intro x y xp yp; rw [abs_of_nonneg (add_nonneg xp yp)]
    rcases le_total x y with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l),min_eq_left l]; constructor <;> ring
    · rw [abs_of_nonneg (sub_nonneg.mpr l),min_eq_right l]; constructor <;> ring
  · rintro ⟨a,b,f⟩; have h := fromFit a b f; exact ⟨h.2.2.1,h.2.2.2.1⟩
  · intro a b f; obtain ⟨sum,d,_,_,eq⟩ := fromFit a b f
    dsimp only [A,B]; rw [sum,d]; rcases le_total a b with l|l
    · rw [min_eq_left l,max_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]; exact ⟨by ring,by ring,eq⟩
    · rw [min_eq_right l,max_eq_left l,abs_of_nonneg (sub_nonneg.mpr l)]; exact ⟨by ring,by ring,eq⟩

end InformationTheory
