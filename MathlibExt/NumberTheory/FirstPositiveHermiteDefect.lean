/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass
import MathlibExt.NumberTheory.QuadraticForms.ReducedFormBounds
import Mathlib.Tactic

/-! # The first positive determinant gap at fixed binary minimum -/

namespace MetaMathlibExt
open BinaryQuadraticForm
private abbrev val (f : ℤ × ℤ × ℤ) (x y : ℤ) := f.1*x^2+f.2.1*x*y+f.2.2*y^2
private abbrev vals (f : ℤ × ℤ × ℤ) := {m : ℤ | 0<m ∧ ∃ x y : ℤ, val f x y=m}
private lemma included {f g} (e : ProperlyEquivalent f g) : vals g⊆vals f := by
  obtain ⟨M,rfl⟩ := e; rintro m ⟨P,x,y,rfl⟩; refine ⟨P,M 0 0*x+M 0 1*y,M 1 0*x+M 1 1*y,?_⟩
  exact (substitute_eval f M x y).symm
private lemma minRed {a b c : ℤ} (R : IsGaussReduced a b c) : IsLeast (vals (a,b,c)) a := by
  refine ⟨⟨R.pos,1,0,by dsimp [val]; ring⟩,?_⟩; rintro n ⟨H,x,y,rfl⟩; change a≤a*x^2+b*x*y+c*y^2
  by_cases Y : y=0
  · subst y; simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at H ⊢
    have T : x≠0 := fun e ↦ by subst x; simp [val] at H
    nlinarith [mul_nonneg R.pos.le (show 0≤x^2-1 by have := sq_pos_of_ne_zero T; omega)]
  · exact R.le.trans (R.le_eval_of_ne_zero Y)
private abbrev defect (m a b c : ℤ) := 4*a*c-b^2-3*m^2
private abbrev first (m : ℤ) := if m%2=1 then 2*m-1 else 4*m-4
private abbrev mid (m : ℤ) := if m%2=1 then m-1 else m-2
private lemma gap {m b c : ℤ} (R : IsGaussReduced m b c) (E : 2 ∣ b)
    (P : 0 < defect m m b c) :
    first m≤defect m m b c ∧ (defect m m b c=first m → c=m ∧ b=mid m) := by
  have M := R.pos; have C := R.le; have B := R.abs_le; let t := |b|
  have T : t^2=b^2 := sq_abs b; have nT : 0≤t := abs_nonneg _
  have even : 2∣t := by rcases abs_choice b with h|h <;> dsimp only [t] <;> rw [h] <;> simp [E]
  by_cases K : c=m
  · subst c; have sign : 0≤b := R.boundary (Or.inr rfl); have tB : t=b := abs_of_nonneg sign
    have ne : t≠m := fun e ↦ by dsimp only [defect] at P; nlinarith [T,e]
    have le : t≤mid m := by dsimp only [mid]; split_ifs <;> omega
    have nmid : 0≤mid m := le_trans nT le
    have mm : m^2-(mid m)^2=first m := by dsimp [first,mid]; split_ifs <;> ring
    change _≤4*m*m-b^2-3*m^2 ∧ _; constructor
    · nlinarith only [mm,T,sq_le_sq₀ nT nmid |>.mpr le]
    · intro h; change 4*m*m-b^2-3*m^2=first m at h
      exact ⟨rfl,(sq_eq_sq₀ sign nmid).mp (by nlinarith only [h,mm])⟩
  · have C' : m+1≤c := by omega
    have TT : b^2≤m^2 := T ▸ ((sq_le_sq₀ nT M.le).mpr B)
    have big : 4*m≤defect m m b c := by
      dsimp only [defect]
      nlinarith only [TT,mul_le_mul_of_nonneg_left C' M.le]
    have F : first m<4*m := by dsimp [first]; split_ifs <;> omega
    exact ⟨F.le.trans big,fun e ↦ False.elim ((F.trans_le big).ne e.symm)⟩

/-- **The first positive Hermite defect at a fixed integral binary minimum.**
For a positive definite $Q=Ax^2+2Bxy+Cy^2$ with $A,B,C\in\mathbb Z$, let $m$ be its least value at a
nonzero integer point and put $D=4(AC-B^2)-3m^2$. If $D>0$, its sharp lower bound is $2m-1$ for odd
$m$ and $4m-4$ for even $m$. The attaining forms have equal end coefficients $m$ and middle
coefficient $2B$, up to sign, $m-1$ or $m-2$ respectively; the two signs differ by a proper change
of variables.

Source: K. Conrad, [*Dirichlet's unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf),
Appendix, Theorem A.1, p. 26, for the planar bound. The positive gap and its extremizers
are derived here. -/
public theorem the_first_positive_hermite_defect_of_an_integral_binary_quadratic_form
    (m : ℤ) (M : 0 < m) :
    let h := if m%2=1 then m-1 else m-2; let g := if m%2=1 then 2*m-1 else 4*m-4
    IsLeast {n : ℤ | 0<n ∧ ∃ x y : ℤ, m*x^2+h*x*y+m*y^2=n} m ∧
      0<4*m^2-h^2-3*m^2 ∧ 4*m^2-h^2-3*m^2=g ∧
      ∀ A B C : ℤ, 0<A → B^2<A*C → IsLeast {n : ℤ | 0<n ∧ ∃ x y : ℤ, A*x^2+2*B*x*y+C*y^2=n} m →
        let D := 4*(A*C-B^2)-3*m^2
        0<D → g≤D ∧ (D=g ↔ ProperlyEquivalent (A,2*B,C) (m,h,m) ∨ ProperlyEquivalent (A,2*B,C) (m,
            -h,m)) := by
  have h : 0≤mid m ∧ mid m<m := by dsimp [mid]; split_ifs <;> omega
  have mm : m^2-(mid m)^2=first m := by dsimp [mid,first]; split_ifs <;> ring
  have fpos : 0<first m := by dsimp [first]; split_ifs <;> omega
  have red : IsGaussReduced m (mid m) m := ⟨M,
      by dsimp [discrim]; nlinarith [(sq_lt_sq₀ h.1 M.le).mpr h.2],
      by rw [abs_of_nonneg h.1]; exact h.2.le,le_rfl,fun _ ↦ h.1⟩
  refine ⟨minRed red,by nlinarith only [mm,fpos],by nlinarith only [mm],?_⟩
  intro A B C A0 D0 min D0' hpos; let f := (A,2*B,C)
  obtain ⟨⟨a,b,c⟩,⟨eq,R⟩,_⟩ := existsUnique_gaussReduced_properlyEquivalent f A0
      (by change (2*B)^2-4*A*C<0; nlinarith)
  have same := Set.Subset.antisymm (included eq) (included eq.symm)
  have N : a=m := (minRed R).unique (same ▸ min)
  subst a; have disc := eq.discrim_eq; change b^2-4*m*c=(2*B)^2-4*A*C at disc
  have E : 2∣b := by
    by_contra no
    obtain ⟨k,K⟩ : Odd b := Int.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using no)
    have T : 2*(2*k^2+2*k-2*m*c-2*B^2+2*A*C) = -1 := by rw [K] at disc; linear_combination disc
    omega
  have D : defect m m b c=4*(A*C-B^2)-3*m^2 := by dsimp [defect]; linear_combination -disc
  change IsGaussReduced m b c at R
  obtain ⟨L,H⟩ := gap R E (D.symm ▸ hpos); refine ⟨L.trans_eq D,?_,?_⟩
  · intro T; obtain ⟨C,B⟩ := H (D.trans T); exact Or.inl (by rwa [C,B] at eq)
  · rintro (h|h) <;> have T := h.discrim_eq <;> dsimp [discrim] at T <;> nlinarith only [T,mm]

end MetaMathlibExt
