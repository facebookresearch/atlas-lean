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

/-- **Six low-order readings identify an unknown single-coordinate sign fault.**
Three independent signs have unknown nonzero means. On each trial exactly one coordinate is
flipped, independently of the signs, and all three fault locations have positive probability.
Writing $a_i=1-2q_i$ for the fault attenuations gives $\sum a_i=1$ and $a_i<1$. The named
single means and the three named pair products identify both the source means and the fault
probabilities. The three-way product is not observed. One coordinate may be flipped on
exactly half the trials: it then disappears from the list of single means but is still
identifiable. The assertion compares signed means, not just their magnitudes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464, considers a binary additive-noise channel.
Proved here: calibration from first and second moments for exactly one hidden fault.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem single_fault_sign_panel_inverse (a b c A B C x y z X Y Z : ℝ)
    (s : a + b + c = 1) (S : A + B + C = 1) (p : a < 1 ∧ b < 1 ∧ c < 1)
    (P : A < 1 ∧ B < 1 ∧ C < 1) (nz : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0)
    (NZ : X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0) :
    let obs := fun a b c x y z : ℝ => (a*x,b*y,c*z,-a*y*z,-b*x*z,-c*x*y)
    obs a b c x y z=obs A B C X Y Z ↔ a=A ∧ b=B ∧ c=C ∧ x=X ∧ y=Y ∧ z=Z := by
  intro obs; constructor
  · intro eq; dsimp only [obs] at eq; simp only [Prod.mk.injEq] at eq
    obtain ⟨e₁,e₂,e₃,d₁,d₂,d₃⟩ := eq; let t := X/x; let u := Y/y; let v := Z/z
    have tx : t*x=X := div_mul_cancel₀ _ nz.1; have uy : u*y=Y := div_mul_cancel₀ _ nz.2.1
    have vz : v*z=Z := div_mul_cancel₀ _ nz.2.2
    have tn : t≠0 := div_ne_zero NZ.1 nz.1; have un : u≠0 := div_ne_zero NZ.2.1 nz.2.1
    have vn : v≠0 := div_ne_zero NZ.2.2 nz.2.2
    rw [←tx] at e₁ d₂ d₃; rw [←uy] at e₂ d₁ d₃; rw [←vz] at e₃ d₁ d₂
    have aa : a=A*t := by apply mul_right_cancel₀ nz.1; linear_combination e₁
    have bb : b=B*u := by apply mul_right_cancel₀ nz.2.1; linear_combination e₂
    have cc : c=C*v := by apply mul_right_cancel₀ nz.2.2; linear_combination e₃
    have r₁ (ne : A≠0) : t=u*v := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ne nz.2.1) nz.2.2); rw [aa] at d₁
      linear_combination -d₁
    have r₂ (ne : B≠0) : u=t*v := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ne nz.1) nz.2.2); rw [bb] at d₂
      linear_combination -d₂
    have r₃ (ne : C≠0) : v=t*u := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ne nz.1) nz.2.1); rw [cc] at d₃
      linear_combination -d₃
    have lost (l m t u v : ℝ) (ls : l+m=1) (lp : 0<l) (mp : 0<m) (op : 0<l*u)
        (oq : 0<m*v) (fit : l*u+m*v=1) (j : u=t*v) (k : v=t*u) : t=1 ∧ u=1 ∧ v=1 := by
      have up := pos_of_mul_pos_right op lp.le; have vp := pos_of_mul_pos_right oq mp.le
      have tp : 0<t := pos_of_mul_pos_left (j ▸ up) vp.le
      have sq : t^2=1^2 := by apply mul_right_cancel₀ up.ne'; linear_combination -(j+t*k)
      have one := (sq_eq_sq₀ tp.le zero_le_one).mp sq; rw [one,one_mul] at j
      have uu : u=1 := by rw [←j] at fit; linear_combination fit-u*ls
      exact ⟨one,uu,j ▸ uu⟩
    have each : t=1 ∧ u=1 ∧ v=1 := by
      by_cases na : A=0
      · have az : a=0 := by rw [aa,na,zero_mul]
        have bl : 0<B := by linarith only [na,S,P.2.2]
        have cl : 0<C := by linarith only [na,S,P.2.1]
        apply lost B C _ _ _ (by linarith only [S,na]) bl cl
        · linarith only [s,az,p.2.2,bb]
        · linarith only [s,az,p.2.1,cc]
        · linarith only [s,az,bb,cc]
        · exact r₂ bl.ne'
        · exact r₃ cl.ne'
      by_cases nb : B=0
      · have bz : b=0 := by rw [bb,nb,zero_mul]
        have al : 0<A := by linarith only [nb,S,P.2.2]
        have cl : 0<C := by linarith only [nb,S,P.1]
        have hit := lost A C u t v (by linarith only [S,nb]) al cl
          (by linarith only [s,bz,p.2.2,aa]) (by linarith only [s,bz,p.1,cc])
          (by linarith only [s,bz,aa,cc]) (r₁ na) (by rw [mul_comm u]; exact r₃ cl.ne')
        exact ⟨hit.2.1,hit.1,hit.2.2⟩
      by_cases nc : C=0
      · have cz : c=0 := by rw [cc,nc,zero_mul]
        have al : 0<A := by linarith only [nc,S,P.2.1]
        have bl : 0<B := by linarith only [nc,S,P.1]
        have hit := lost A B v t u (by linarith only [S,nc]) al bl
          (by linarith only [s,cz,p.2.1,aa]) (by linarith only [s,cz,p.1,bb])
          (by linarith only [s,cz,aa,bb]) (by rw [mul_comm v]; exact r₁ na)
          (by rw [mul_comm v]; exact r₂ nb)
        exact ⟨hit.2.1,hit.2.2,hit.1⟩
      have v₁ := r₁ na; have v₂ := r₂ nb; have v₃ := r₃ nc
      have case' f (sq : f^2=(1:ℝ)^2) := sq_eq_sq_iff_eq_or_eq_neg.mp sq
      have rt : t^2=1^2 := by apply mul_right_cancel₀ un; linear_combination -(v₂+t*v₃)
      have ru : u^2=1^2 := by apply mul_right_cancel₀ tn; linear_combination -(v₁+u*v₃)
      rcases case' t rt with l|l <;> rcases case' u ru with m|m <;> rw [l,m] at v₃
      all_goals norm_num at v₃; rw [l] at aa; rw [m] at bb; rw [v₃] at cc
      · exact ⟨l,m,v₃⟩
      · exfalso; linarith only [s,S,aa,bb,cc,P.1]
      · exfalso; linarith only [s,S,aa,bb,cc,P.2.1]
      · exfalso; linarith only [s,S,aa,bb,cc,P.2.2]
    rw [each.1,mul_one] at aa; rw [each.2.1,mul_one] at bb; rw [each.2.2,mul_one] at cc
    rw [each.1,one_mul] at tx; rw [each.2.1,one_mul] at uy; rw [each.2.2,one_mul] at vz
    exact ⟨aa,bb,cc,tx,uy,vz⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl

end InformationTheory
