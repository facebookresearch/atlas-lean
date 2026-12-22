/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Single shared slot in two independent coverage probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers through their address outputs. The two
independent designs and their worst named-target criterion are separate here.
-/

@[expose] public section
namespace MathlibExt.Probability.OddIndependentProbeCoverage
open Finset

/-- **Chance that one of two independent probes sees a specified label.**
The probes may use different address laws. If the target has masses $p,q$ in
those laws the experiment fails precisely when both probes miss it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers by their output addresses. This
target-specific two-probe coverage criterion is defined here. -/
def cover (p q : ℝ) := p+q-p*q

private theorem levels {I : Type*} [Fintype I] [DecidableEq I] (H : Finset I) (a b : ℝ) :
    (∑ i,if i∈H then a else b)=(H.card:ℝ)*a+((Fintype.card I:ℝ)-H.card)*b := by
  classical
  rw [←H.sum_add_sum_compl (fun i ↦ if i∈H then a else b)]
  rw [sum_eq_card_nsmul (b:=a) (fun i hi ↦ ite_eq_left hi),
    sum_eq_card_nsmul (b:=b) (fun i hi ↦ ite_eq_right (mem_compl.mp hi)),card_compl]
  simp [Nat.cast_sub (card_le_univ H),nsmul_eq_mul]

/-- **Odd directory capacity forces exactly one shared label at optimal coverage.**
There are $2k+1$ labels, with $k>0$. Let $t>0$ satisfy $t+(kt)^2=1$ and set
$s=1-kt$. The probes can give every target hit probability $t$. Among
nonnegative unit-sum laws the only designs covering every label at least this
well put mass $s$ in both probes on one label. Each probe alone covers exactly
$k$ of the remaining labels, with mass $t$ on each and zero in the other probe.
Consequently no design strictly improves the worst hit probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan samples addresses to estimate averages. The sharp coverage
allocation and necessity of a shared label for independent probes are proved here. -/
theorem optimum {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (pk : 0 < k)
    (size : Fintype.card I = 2 * k + 1) (t : ℝ) (pt : 0 < t) (root : t + (k * t) ^ 2 = 1) :
    let s := 1-k*t
    let legal := fun p q : I → ℝ ↦ (∀ i,0≤p i ∧ 0≤q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1
    let split := fun p q : I → ℝ ↦ ∃ E : Finset I,∃ a∉E,E.card=k ∧
      (∀ i,p i=(if i∈E then t else 0)+(if i=a then s else 0)) ∧
      ∀ i,q i=(if i∈insert a E then 0 else t)+(if i=a then s else 0)
    (∃ p q,legal p q ∧ ∀ i,cover (p i) (q i)=t) ∧
      ∀ p q,legal p q → ((∀ i,t≤cover (p i) (q i)) ↔ split p q) := by
  classical
  intro s legal split; let m : ℝ := k*t
  have pm : 0<m := mul_pos (by exact_mod_cast pk) pt
  have rt : t+m^2=1 := root
  have m1 : m<1 := by nlinarith only [rt,pt,pm]
  have sm : s+m=1 := by dsimp [s,m]; ring
  have ps : 0<s := by linarith only [sm,m1]
  have st : t-s=m*s := by rw [show s=1-m by linarith only [sm]]; linear_combination rt
  have less : s<t := sub_pos.mp (st ▸ mul_pos pm ps)
  have diff : 0<t-m*t := by nlinarith only [mul_pos pt (sub_pos.mpr m1)]
  have total : (Fintype.card I:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast size
  have kt : (k:ℝ)*t=m := rfl
  have budget : (k:ℝ)*(m*t)+((k:ℝ)+1)*t=1+m := by linear_combination (m+1)*kt+rt
  have valid (p q : I → ℝ) (model : split p q) : legal p q ∧ ∀ i,cover (p i) (q i)=t := by
    obtain ⟨E,a,ae,card,P,Q⟩ := model
    have n : (E.card:ℝ)=k := by exact_mod_cast card
    have n' : ((insert a E).card:ℝ)=k+1 := by rw [card_insert_of_notMem ae,card]; push_cast; rfl
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i; rw [P,Q]; constructor <;> positivity
    · simp_rw [P]; rw [sum_add_distrib,levels]; simp [n,kt]; linarith only [sm]
    · simp_rw [Q]; rw [sum_add_distrib,levels]
      simp only [mul_zero,zero_add,sum_ite_eq',mem_univ,ite_true,n',total]
      linear_combination kt+sm
    · intro i; rw [P,Q]; by_cases h : i=a
      · subst i; simp [ae,cover]; nlinarith only [sm,st,show m*s=(1-s)*s by rw [←sm]; ring]
      · by_cases e : i∈E <;> simp [cover,h,e]
  constructor
  · obtain ⟨E,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset I)) (n:=k)
      (by rw [card_univ,size]; omega)
    obtain ⟨a,_,out⟩ := exists_mem_notMem_of_card_lt_card (s:=E) (t:=univ)
      (by rw [sz,card_univ,size]; omega)
    exact ⟨_,_,valid _ _ ⟨E,a,out,sz,fun _ ↦ rfl,fun _ ↦ rfl⟩⟩
  · intro p q ok; refine ⟨?_,fun fit i ↦ ((valid p q fit).2 i).ge⟩; intro floor
    let H := univ.filter (fun i ↦ s<p i); have mem i : i∈H ↔ s<p i := by simp [H]
    have bounds i := ok.1 i
    have lo i (h : p i≤s) : t≤q i+m*p i := by
      have live : 0<1-p i := by linarith only [h,sm,pm]
      apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_right (a:=1-p i) _ live
      dsimp [cover] at floor
      nlinarith only [floor i,mul_nonneg (mul_nonneg pm.le (bounds i).1) (sub_nonneg.mpr h),
        congrArg (fun x : ℝ ↦ x*p i) st,
        congrArg (fun x : ℝ ↦ x*p i) sm]
    have hi i (h : s<p i) : t≤p i+m*q i := by
      have gap := mul_nonneg (sub_nonneg.mpr h.le) (bounds i).2; dsimp only [cover] at floor
      nlinarith only [gap,floor i,congrArg (fun x : ℝ ↦ x*q i) sm]
    have basic i : m*t≤p i+m*q i ∧ m*t≤q i+m*p i := by
      have z := mul_le_mul_of_nonneg_left (floor i) pm.le; dsimp only [cover] at z
      have drop := mul_nonneg (mul_nonneg pm.le (bounds i).1) (bounds i).2
      constructor <;> nlinarith only [z,drop,
        mul_nonneg (sub_nonneg.mpr m1.le) (bounds i).1,
        mul_nonneg (sub_nonneg.mpr m1.le) (bounds i).2]
    have cols i (_ : i∈(univ : Finset I)) : (if i∈H then t else m*t)≤p i+m*q i := by
      by_cases h : i∈H
      · simpa only [ite_eq_left h] using hi i ((mem i).mp h)
      · simpa only [ite_eq_right h] using (basic i).1
    have rows i (_ : i∈(univ : Finset I)) : (if i∈H then m*t else t)≤q i+m*p i := by
      by_cases h : i∈H
      · simpa only [ite_eq_left h] using (basic i).2
      · simpa only [ite_eq_right h] using lo i (le_of_not_gt (mt (mem i).mpr h))
    have exactRows {f g : I → ℝ} (bound : ∀ i∈(univ : Finset I),f i≤g i)
        (rev : (∑ i,g i)≤∑ i,f i) : ∀ i,f i=g i :=
      fun i ↦ (sum_eq_sum_iff_of_le bound).mp (le_antisymm (sum_le_sum bound) rev) i (mem_univ _)
    have Psum : (∑ i,(p i+m*q i))=1+m := by rw [sum_add_distrib,←mul_sum,ok.2.1,ok.2.2,mul_one]
    have Qsum : (∑ i,(q i+m*p i))=1+m := by rw [sum_add_distrib,←mul_sum,ok.2.1,ok.2.2,mul_one]
    have count : H.card≤k := by
      by_contra! big; have h : (k:ℝ)+1≤H.card := by exact_mod_cast big
      have sat := exactRows cols (by
        rw [Psum,levels,total]
        nlinarith only [budget,mul_nonneg (sub_nonneg.mpr h) diff.le])
      have cap i (f : i∈H) : p i=t := by
        have h := sat i; rw [ite_eq_left f] at h; have m' := (mem i).mp f
        have z : (p i-s)*q i≤0 := by
          dsimp only [cover] at floor
          nlinarith only [floor i,h,congrArg (fun x : ℝ ↦ x*q i) sm]
        have zz := nonpos_of_mul_nonpos_right z (sub_pos.mpr m')
        have eq := le_antisymm zz (bounds i).2
        rw [eq] at h
        linarith only [h]
      have upper := sum_le_sum_of_subset_of_nonneg (f:=p) (subset_univ H) (fun i _ _ ↦ (bounds i).1)
      rw [ok.2.1,sum_eq_card_nsmul cap,nsmul_eq_mul] at upper
      nlinarith only [upper,mul_nonneg (sub_nonneg.mpr h) pt.le,kt,less,sm]
    have hc : (H.card:ℝ)≤k := by exact_mod_cast count
    have sat := exactRows rows (by
      rw [Qsum,levels,total]
      nlinarith only [budget,mul_nonneg (sub_nonneg.mpr hc) diff.le])
    have sizeH : H.card=k := by
      have e := sum_congr (s₁:=univ) rfl (fun i _ ↦ sat i); rw [levels,Qsum,total] at e
      have z : ((H.card:ℝ)-k)*(t-m*t)=0 := by linear_combination budget-e
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right diff.ne')
    have big i (h : i∈H) : p i=t ∧ q i=0 := by
      have z := sat i; rw [ite_eq_left h] at z; have f := mul_le_mul_of_nonneg_left (floor i) pm.le
      dsimp only [cover] at f
      have neg : (1-m)*q i≤0 := by
        nlinarith only [z,f,mul_nonneg (mul_nonneg pm.le (bounds i).1) (bounds i).2]
      have eq := le_antisymm (nonpos_of_mul_nonpos_right neg (sub_pos.mpr m1)) (bounds i).2
      rw [eq,zero_add] at z; exact ⟨(mul_left_cancel₀ pm.ne' z).symm,eq⟩
    have little i (h : i∉H) : (p i=0 ∧ q i=t) ∨ (p i=s ∧ q i=s) := by
      have z := sat i; rw [ite_eq_right h] at z; have f := floor i; dsimp only [cover] at f
      have v : (m*p i)*(s-p i)=0 := by
        apply le_antisymm _ (mul_nonneg (mul_nonneg pm.le (bounds i).1)
          (sub_nonneg.mpr (le_of_not_gt (mt (mem i).mpr h))))
        nlinarith only [f,
          congrArg (fun x : ℝ ↦ x*(1-p i)) z,
          congrArg (fun x : ℝ ↦ x*p i) st,
          congrArg (fun x : ℝ ↦ x*p i) sm]
      rcases mul_eq_zero.mp v with v|v
      · have pz := (mul_eq_zero.mp v).resolve_left pm.ne'
        exact Or.inl ⟨pz,by simpa [pz] using z.symm⟩
      · have eq : p i=s := by linarith only [v]
        rw [eq] at z; exact Or.inr ⟨eq,by linarith only [z,st]⟩
    let J := univ.filter (fun i ↦ i∉H ∧ p i=s)
    have form i : p i=(if i∈H then t else 0)+(if i∈J then s else 0) := by
      by_cases h : i∈H
      · simp [J,h,(big i h).1]
      · rcases little i h with v|v <;> simp [J,h,v.1,Ne.symm ps.ne']
    have e := sum_congr (s₁:=univ) rfl (fun i _ ↦ form i)
    rw [ok.2.1,sum_add_distrib,levels,levels,sizeH] at e
    have jc : J.card=1 := by
      have eq : (J.card:ℝ)=1 := by apply mul_right_cancel₀ ps.ne'; linarith only [e,sm,kt]
      exact_mod_cast eq
    obtain ⟨o,one⟩ := card_eq_one.mp jc; have oj : o∈J := one ▸ mem_singleton_self o
    have oinfo := (mem_filter.mp oj).2
    refine ⟨H,o,oinfo.1,sizeH,fun i ↦ by simpa only [one,mem_singleton] using form i,?_⟩
    intro i; by_cases h : i∈H
    · have ne : i≠o := fun z ↦ oinfo.1 (z ▸ h); simp [h,ne,(big i h).2]
    · rcases little i h with v|v
      · have ne : i≠o := by rintro rfl; linarith only [oinfo.2,v.1,ps]
        simp [h,ne,v.2]
      · have inside : i∈J := mem_filter.mpr ⟨mem_univ _,h,v.1⟩; rw [one,mem_singleton] at inside
        subst i; simpa using v.2

end MathlibExt.Probability.OddIndependentProbeCoverage
