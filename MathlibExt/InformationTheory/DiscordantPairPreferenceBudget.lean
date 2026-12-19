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
open Set

/-- **Debiasing a discordant pair needs its strongest preference at a geometric-mean boundary.**
Draw twice independently from three labels of probabilities $a>b>c>0$ with sum one, keeping only
unequal pairs. Return one of the two observed labels. Require its unconditional law among
retained pairs to be the original law. For each pair let its signed preference be twice the
probability of returning the heavier label minus one. Minimize the largest absolute preference.
Write $A=a-(b^2+c^2)/(b+c)$ and $C=(a^2+b^2)/(a+b)-c$. The optimum is $\max(A,C)$, with a unique
triple of preferences. If $ac\ge b^2$, both pairs incident to $a$ must use $A$; the $bc$
preference is $((a+b)C-aA)/b$. If $ac<b^2$, both pairs incident to $c$ must use $C$; the $ab$
preference is $((b+c)A-cC)/b$. All three coincide at equality.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.5, p. 266, considers a finite source alphabet.
Proved here: the unique minimum-preference selector after resampling equal pairs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem discordant_pair_preference_budget (a b c : ℝ) (ord : 0 < c ∧ c < b ∧ b < a)
    (unit : a + b + c = 1) :
    let Z:=2*(a*b+a*c+b*c); let A:=a-(b^2+c^2)/(b+c); let C:=(a^2+b^2)/(a+b)-c
    let fits:=fun u v w : ℝ=>|u|≤1 ∧ |v|≤1 ∧ |w|≤1 ∧
      a*b*(1+u)+a*c*(1+v)=a*Z ∧ a*b*(1-u)+b*c*(1+w)=b*Z ∧ a*c*(1-v)+b*c*(1-w)=c*Z
    let M:=max A C; let U:=if b^2≤a*c then A else ((b+c)*A-c*C)/b
    let W:=if b^2≤a*c then ((a+b)*C-a*A)/b else C
    IsLeast {m | ∃ u v w,fits u v w ∧ m=max |u| (max |v| |w|)} M ∧
      ∀ u v w,fits u v w → (max |u| (max |v| |w|)≤M ↔ u=U ∧ v=M ∧ w=W) := by
  intro Z A C fits M U W; obtain ⟨cp,cb,ba⟩:=ord; have bp:=cp.trans cb; have ap:=bp.trans ba
  have ae : (b+c)*A=(b+c)*(a-b)+c*(b-c) := by dsimp only [A]; field_simp; ring
  have ce : (a+b)*C=(a+b)*(b-c)+a*(a-b) := by dsimp only [C]; field_simp; ring
  have ag : 0<A := by
    apply pos_of_mul_pos_right _ (add_pos bp cp).le
    nlinarith only [ae,mul_pos (add_pos bp cp) (sub_pos.mpr ba),mul_pos cp (sub_pos.mpr cb)]
  have cg : 0<C := by
    apply pos_of_mul_pos_right _ (add_pos ap bp).le
    nlinarith only [ce,mul_pos (add_pos ap bp) (sub_pos.mpr cb),mul_pos ap (sub_pos.mpr ba)]
  have au : A<a-c := by
    apply lt_of_mul_lt_mul_left _ (add_pos bp cp).le
    nlinarith only [ae,mul_pos bp (sub_pos.mpr cb)]
  have cu : C<a-c := by
    apply lt_of_mul_lt_mul_left _ (add_pos ap bp).le
    nlinarith only [ce,mul_pos bp (sub_pos.mpr ba)]
  have mu : M<1 := max_lt (by linarith) (by linarith)
  have cmp : C≤A ↔ b^2≤a*c := by
    have e : (b+c)*(a+b)*(A-C)=2*b*(a*c-b^2) := by linear_combination (a+b)*ae-(b+c)*ce
    constructor <;> intro h <;> by_contra! bad
    · nlinarith only [e,mul_nonneg (mul_pos (add_pos bp cp) (add_pos ap bp)).le (sub_nonneg.mpr h),
        mul_neg_of_pos_of_neg (by positivity : 0<2*b) (sub_neg.mpr bad)]
    · nlinarith only [e,mul_neg_of_pos_of_neg
        (mul_pos (add_pos bp cp) (add_pos ap bp)) (sub_neg.mpr bad),
        mul_nonneg (show 0≤2*b by positivity) (sub_nonneg.mpr h)]
  have equations u v w : fits u v w ↔ |u|≤1 ∧ |v|≤1 ∧ |w|≤1 ∧
      b*u+c*v=(b+c)*A ∧ a*v+b*w=(a+b)*C := by
    have ea : Z-(b+c)=(b+c)*A := by dsimp only [Z]; linear_combination (b+c)*unit-ae
    have ec : (a+b)-Z=(a+b)*C := by dsimp only [Z]; linear_combination -(a+b)*unit-ce
    constructor
    · rintro ⟨i,j,k,l,_,n⟩; refine ⟨i,j,k,?_,?_⟩
      · apply mul_left_cancel₀ ap.ne'; linear_combination l+a*ea
      · apply mul_left_cancel₀ cp.ne'; linear_combination -n+c*ec
    · rintro ⟨i,j,k,l,n⟩; refine ⟨i,j,k,?_,?_,?_⟩
      · linear_combination a*l-a*ea
      · have sum : a*Z+b*Z+c*Z=Z := by linear_combination Z*unit
        dsimp only [Z] at *; linear_combination -a*l+a*ea+c*n-c*ec-sum
      · linear_combination -c*n+c*ec
  have UU : 0<U ∧ U≤M ∧ b*U+c*M=(b+c)*A := by
    by_cases h : b^2≤a*c
    · rw [show U=A from ite_eq_left h,show M=A from max_eq_left (cmp.mpr h)]
      exact ⟨ag,le_rfl,by ring⟩
    · rw [show U=_ from ite_eq_right h,
        show M=C from max_eq_right (lt_of_not_ge (fun z=>h (cmp.mp z))).le]
      have hi:=lt_of_not_ge (fun z=>h (cmp.mp z)); refine ⟨div_pos ?_ bp,(div_le_iff₀ bp).mpr ?_,?_⟩
      · nlinarith only [ae,mul_lt_mul_of_pos_left cu cp,mul_pos bp (sub_pos.mpr ba)]
      · nlinarith only [mul_pos (add_pos bp cp) (sub_pos.mpr hi)]
      · field_simp; ring
  have WW : 0<W ∧ W≤M ∧ a*M+b*W=(a+b)*C := by
    by_cases h : b^2≤a*c
    · rw [show W=_ from ite_eq_left h,show M=A from max_eq_left (cmp.mpr h)]
      refine ⟨div_pos ?_ bp,(div_le_iff₀ bp).mpr ?_,?_⟩
      · nlinarith only [ce,mul_lt_mul_of_pos_left au ap,mul_pos bp (sub_pos.mpr cb)]
      · nlinarith only [mul_le_mul_of_nonneg_left (cmp.mpr h) (add_pos ap bp).le]
      · field_simp; ring
    · rw [show W=C from ite_eq_right h,
        show M=C from max_eq_right (lt_of_not_ge (fun z=>h (cmp.mp z))).le]
      exact ⟨cg,le_rfl,by ring⟩
  have mp : 0<M := ag.trans_le (le_max_left ..)
  have att : fits U M W := (equations ..).mpr ⟨by rw [abs_of_pos UU.1]; exact UU.2.1.trans mu.le,
    by rw [abs_of_pos mp]; exact mu.le,
    by rw [abs_of_pos WW.1]; exact WW.2.1.trans mu.le,UU.2.2,WW.2.2⟩
  have cost : max |U| (max |M| |W|)=M := by
    simp only [abs_of_pos UU.1,abs_of_pos mp,abs_of_pos WW.1,
    max_eq_left WW.2.1,max_eq_right UU.2.1]
  have bound u v w (ok : fits u v w) (m : ℝ) (le : max |u| (max |v| |w|)≤m) : M≤m := by
    obtain ⟨_,_,_,l,n⟩:=(equations ..).mp ok; simp only [max_le_iff,abs_le] at le
    apply max_le <;> by_contra! bad
    · nlinarith only [l,mul_le_mul_of_nonneg_left le.1.2 bp.le,
        mul_le_mul_of_nonneg_left le.2.1.2 cp.le,
        mul_pos (add_pos bp cp) (sub_pos.mpr bad)]
    · nlinarith only [n,mul_le_mul_of_nonneg_left le.2.1.2 ap.le,
        mul_le_mul_of_nonneg_left le.2.2.2 bp.le,
        mul_pos (add_pos ap bp) (sub_pos.mpr bad)]
  refine ⟨⟨⟨U,M,W,att,cost.symm⟩,?_⟩,?_⟩
  · rintro m ⟨u,v,w,ok,rfl⟩; exact bound _ _ _ ok _ le_rfl
  · intro u v w ok; constructor
    · intro le; obtain ⟨_,_,_,l,n⟩:=(equations ..).mp ok; simp only [max_le_iff,abs_le] at le
      have vm : v=M := by
        apply le_antisymm le.2.1.2; by_contra! bad; rcases le_total A C with low|high
        · have z : M=C := max_eq_right low; rw [←z] at n
          nlinarith only [n,mul_lt_mul_of_pos_left bad ap,
            mul_le_mul_of_nonneg_left le.2.2.2 bp.le]
        · have z : M=A := max_eq_left high; rw [←z] at l
          nlinarith only [l,mul_lt_mul_of_pos_left bad cp,
            mul_le_mul_of_nonneg_left le.1.2 bp.le]
      refine ⟨?_,vm,?_⟩
      · apply mul_left_cancel₀ bp.ne'; rw [vm] at l; linear_combination l-UU.2.2
      · apply mul_left_cancel₀ bp.ne'; rw [vm] at n; linear_combination n-WW.2.2
    · rintro ⟨rfl,rfl,rfl⟩; exact cost.le

end InformationTheory
