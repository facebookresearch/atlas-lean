/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Partial sign information in squared frequency counters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan asks for the moments of a signed stream counter. The
partial-sign prediction problem for independent fair signs is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PartiallyRevealedSignCounter
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Squared stream counter.** Give every key a real frequency weight and a sign
specified by its seed bit. The readout is the square of the signed weighted total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan asks about squared sign counters for a stream's second
frequency moment. Here the signs are fully independent fair bits. -/
noncomputable def counter (w : I → ℝ) (x : I → Bool) := (∑ i,w i*(if x i then 1 else -1))^2

/-- **Least-square prediction from a specified set of signs.** For independent fair
sign bits on a finite ordered key set, predict the squared signed sum after revealing
only the bits in $S$. The optimum keeps the diagonal energy and the pair terms with both
ends revealed. Its mean-square error is four times the sum of squared pair weights over
the remaining unordered pairs. Any function of the revealed bits has excess risk equal
to its squared distance from this predictor. Expectations below are unnormalized sums
over the sign cube, with the cube cardinal multiplying the stated mean-square error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan studies squared stream counters. The conditional predictor
and its exact residual error under partial sign disclosure are proved here. -/
theorem predict (w : I → ℝ) (S : Finset I) :
    let sign := fun (x : I → Bool) i ↦ if x i then (1:ℝ) else -1
    let pairs := (univ : Finset (I × I)).filter (fun e ↦ e.1<e.2)
    let known := pairs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ S); let missing := pairs \ known
    let term := fun (e : I × I) (x : I → Bool) ↦ 2*w e.1*w e.2*(sign x e.1*sign x e.2)
    let h := fun x ↦ (∑ i,(w i)^2)+∑ e ∈ known,term e x
    let N : ℝ := Fintype.card (I → Bool)
    (∑ x,(counter w x-h x)^2)=N*(∑ e ∈ missing,(2*w e.1*w e.2)^2) ∧
      ∀ g : (I → Bool) → ℝ,(∀ x y,(∀ i ∈ S,x i=y i) → g x=g y) →
        (∑ x,(counter w x-g x)^2)=(∑ x,(counter w x-h x)^2)+∑ x,(h x-g x)^2 := by
  classical
  intro sign pairs known missing term h N
  let rest := fun x ↦ ∑ e ∈ missing,term e x
  have s2 x i : (sign x i)^2=1 := by dsimp [sign]; split_ifs <;> ring
  have decomp x : counter w x=h x+rest x := by
    let a := fun i ↦ w i*sign x i
    have split : (∑ i,a i)^2=(∑ i,(a i)^2)+2*(∑ e ∈ pairs,a e.1*a e.2) := by
      rw [sq,sum_mul]; simp_rw [mul_sum]
      rw [← Fintype.sum_prod_type (fun e : I × I ↦ a e.1*a e.2)]
      let b := fun e : I × I ↦ if e.1=e.2 then (a e.1)^2 else 0
      let up := fun e : I × I ↦ if e.1<e.2 then a e.1*a e.2 else 0
      have pt (e : I × I) : a e.1*a e.2=b e+up e+up e.swap := by
        dsimp [b,up]; rcases lt_trichotomy e.1 e.2 with lt|eq|lt
        · simp [lt,lt.ne,not_lt.mpr lt.le]
        · simp [eq,sq]
        · simp [lt,lt.ne.symm,not_lt.mpr lt.le,mul_comm]
      have diag : (∑ e,b e)=∑ i,(a i)^2 := by dsimp [b]; rw [Fintype.sum_prod_type]; simp
      have swap : (∑ e : I × I,up e.swap)=∑ e,up e := Equiv.sum_comp (Equiv.prodComm I I) up
      rw [sum_congr rfl (fun e _ ↦ pt e),sum_add_distrib,sum_add_distrib,diag,swap]
      have upper : (∑ e,up e)=∑ e ∈ pairs,a e.1*a e.2 := by dsimp [up,pairs]; rw [sum_filter]
      rw [upper]; rw [← mul_sum]; ring
    change (∑ i,a i)^2=_; rw [split]
    have cell i : (a i)^2=(w i)^2 := by dsimp [a]; rw [mul_pow,s2,mul_one]
    simp_rw [cell,mul_sum]; have eq e : 2*(a e.1*a e.2)=term e x := by dsimp [a,term]; ring
    simp_rw [eq]; dsimp only [h,rest]
    have full := sum_sdiff (s₁ := known) (s₂ := pairs)
      (f := fun e ↦ term e x) (filter_subset ..)
    change (∑ e ∈ missing,term e x)+(∑ e ∈ known,term e x)=_ at full; linarith
  let inv : Bool ≃ Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  let flip : I → Equiv.Perm (I → Bool) := fun i ↦
    Equiv.piCongrRight (fun j : I ↦ if j=i then inv else Equiv.refl Bool)
  have fbit i (x : I → Bool) j : flip i x j=if j=i then !(x j) else x j := by
    change (if j=i then inv else Equiv.refl Bool) (x j)=_
    split_ifs <;> rfl
  have cancel (i : I) (f : (I → Bool) → ℝ) (neg : ∀ x,f (flip i x)= -f x) : ∑ x,f x=0 := by
    have eq := Equiv.sum_comp (flip i) f; simp_rw [neg,sum_neg_distrib] at eq; linarith
  have changeSign i (x : I → Bool) j : sign (flip i x) j=if j=i then -sign x j else sign x j := by
    dsimp [sign]; rw [fbit]; by_cases h : j=i <;> cases x j <;> simp [h]
  have energy (e d : I × I) (he : e ∈ pairs) (hd : d ∈ pairs) :
      (∑ x,term e x*term d x)=if e=d then N*(2*w e.1*w e.2)^2 else 0 := by
    have el := (mem_filter.mp he).2; have dl := (mem_filter.mp hd).2
    by_cases eq : e=d
    · subst d; rw [ite_eq_left rfl]; have sqr x : term e x*term e x=(2*w e.1*w e.2)^2 := by
        dsimp only [term]; rw [← sq,mul_pow (2*w e.1*w e.2),mul_pow (sign x e.1),s2,s2]; ring
      simp_rw [sqr]; simp [N]
    · rw [ite_eq_right eq]; have one : ∃ i,(i=e.1 ∨ i=e.2) ∧ i≠d.1 ∧ i≠d.2 := by
        by_cases l : e.1=d.1 ∨ e.1=d.2
        · by_cases r : e.2=d.1 ∨ e.2=d.2
          · exfalso; rcases l with l|l <;> rcases r with r|r
            · exact el.ne (l.trans r.symm)
            · exact eq (Prod.ext l r)
            · rw [l,r] at el; exact (lt_asymm dl el)
            · exact el.ne (l.trans r.symm)
          · exact ⟨e.2,Or.inr rfl,fun h ↦ r (Or.inl h),fun h ↦ r (Or.inr h)⟩
        · exact ⟨e.1,Or.inl rfl,fun h ↦ l (Or.inl h),fun h ↦ l (Or.inr h)⟩
      obtain ⟨i,mem,na,nb⟩ := one; apply cancel i; intro x; dsimp only [term]; simp_rw [changeSign]
      rcases mem with rfl|rfl <;> simp [el.ne,el.ne.symm,na.symm,nb.symm]
  have risk : (∑ x,(rest x)^2)=N*(∑ e ∈ missing,(2*w e.1*w e.2)^2) := by
    dsimp only [rest]; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun e he ↦ sum_comm))
    apply sum_congr rfl; intro e he
    have v := mem_sdiff.mp he
    rw [sum_congr rfl (fun d hd ↦ energy e d v.1 (mem_sdiff.mp hd).1)]
    simp only [sum_ite_eq,sq]; exact ite_eq_left he
  have perp (f : (I → Bool) → ℝ) (ok : ∀ x y,(∀ i ∈ S,x i=y i) → f x=f y) : (∑ x,rest x*f x)=0 := by
    dsimp only [rest]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_eq_zero; intro e he
    obtain ⟨left,out⟩ := mem_sdiff.mp he; have el := (mem_filter.mp left).2
    have notBoth : ¬(e.1 ∈ S ∧ e.2 ∈ S) := fun h ↦ out (mem_filter.mpr ⟨left,h⟩)
    have pick : ∃ i,i ∉ S ∧ (i=e.1 ∨ i=e.2) := by by_cases a : e.1 ∈ S <;> grind
    obtain ⟨i,notin,mem⟩ := pick; apply cancel i; intro x
    have eqf := ok (flip i x) x (fun j hj ↦ by
      rw [fbit,ite_eq_right (show j≠i from fun eq ↦ notin (eq ▸ hj))])
    rw [eqf]; dsimp only [term]; simp_rw [changeSign]
    rcases mem with rfl|rfl <;> simp [el.ne,el.ne.symm]
  have localH x y (agree : ∀ i ∈ S,x i=y i) : h x=h y := by
    dsimp only [h]; congr 1; apply sum_congr rfl; intro e he; have inS := (mem_filter.mp he).2
    dsimp only [term,sign]; rw [agree _ inS.1,agree _ inS.2]
  have r x : counter w x-h x=rest x := by
    rw [decomp]; ring
  refine ⟨by simpa only [r] using risk,?_⟩; intro g ok
  have z := perp (fun x ↦ h x-g x) (fun x y a ↦ by rw [localH x y a,ok x y a])
  have id x : (counter w x-g x)^2=(rest x)^2+(h x-g x)^2+2*(rest x*(h x-g x)) := by
    rw [decomp]; ring
  simp_rw [id,sum_add_distrib,← mul_sum,z,mul_zero,add_zero,r]

end MathlibExt.Probability.PartiallyRevealedSignCounter
