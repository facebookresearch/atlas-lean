/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Tail covariances give sharp Poincaré weights for a law on consecutive counts.**
Give positive mass to every integer from zero through $n$. At edge $i$ let $w_i$ be the
covariance of the count and the indicator that it exceeds $i$. Covariance with the count
is the sum of $w_i$ times the successive score increments. Variance is at most the sum of
$w_i$ times their squares. The difference is a nonnegative quadratic form in differences
between increments, with equality precisely for affine scores. For $n>0$ the factor one
is sharp.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, gives an independent-copy expression for variance.
The sharp weighted path inequality, equality criterion and integration-by-parts identity for a
finite count law are proved here. -/
theorem count_path_stein_weights (n : ℕ) (p : Fin (n + 1) → ℝ) (pos : ∀ i, 0 < p i)
    (unit : (∑ i, p i) = 1) :
    let E := fun f : Fin (n+1) → ℝ => ∑ k,p k*f k
    let cov := fun f g => E (fun k => f k*g k)-E f*E g
    let X := fun k : Fin (n+1) => (k.val:ℝ)
    let H := fun (i : Fin n) (k : Fin (n+1)) => if i.val<k.val then (1:ℝ) else 0
    let K := fun i j => cov (H i) (H j)
    let w := fun i => cov X (H i)
    let D := fun (f : Fin (n+1) → ℝ) (i : Fin n) => f i.succ-f i.castSucc
    (∀ i j,0<K i j) ∧ (∀ f,cov X f=∑ i,w i*D f i) ∧ ∀ f,
      (∑ i,w i*(D f i)^2)-cov f f=(∑ i,∑ j,K i j*(D f i-D f j)^2)/2 ∧
        (cov f f=∑ i,w i*(D f i)^2 ↔ ∃ a b : ℝ,∀ k,f k=a+b*X k) := by
  classical
  intro E cov X H K w D
  have reconstruction f k : f k=f 0+∑ i : Fin n,H i k*D f i := by
    induction k using Fin.induction with
    | zero => simp [H]
    | succ k ih =>
      have step i : H i k.succ=H i k.castSucc+(if i=k then 1 else 0) := by
        dsimp only [H]; by_cases eq : i=k
        · subst i; simp
        · have ne : i.val≠k.val := fun e => eq (Fin.ext e)
          change (if i.val<k.val+1 then _ else _)=(if i.val<k.val then _ else _)+_
          split_ifs <;> norm_num <;> omega
      simp_rw [step,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      change f k.succ=f 0+(_+(f k.succ-f k.castSucc)); linarith only [ih]
  have sym i j : K i j=K j i := by
    dsimp only [K,cov]; rw [mul_comm (E (H i))]; congr 1; congr 1; funext k; ring
  have tails i : 0<E (H i) ∧ E (H i)<1 := by
    constructor
    · apply sum_pos' (fun k _ => by dsimp only [H]; split_ifs <;> simp [(pos k).le])
      exact ⟨Fin.last n,mem_univ _,by simp [H,i.isLt,pos]⟩
    · rw [←unit]
      apply sum_lt_sum (fun k _ => by dsimp only [H]; split_ifs <;> simp [(pos k).le])
      exact ⟨0,mem_univ _,by simp [H,pos]⟩
  have upper i j (le : i≤j) : K i j=(1-E (H i))*E (H j) := by
    have prod k : H i k*H j k=H j k := by
      dsimp only [H]; by_cases h : j.val<k.val
      · simp [h,lt_of_le_of_lt (show i.val≤j.val from le) h]
      · simp [h]
    dsimp only [K,cov]; simp_rw [prod]; ring
  have positive i j : 0<K i j := by
    rcases le_total i j with l|l
    · rw [upper _ _ l]; exact mul_pos (sub_pos.mpr (tails i).2) (tails j).1
    · rw [sym,upper _ _ l]; exact mul_pos (sub_pos.mpr (tails j).2) (tails i).1
  have bil f g : cov f g=∑ i,∑ j,D f i*D g j*K i j := by
    have half f g : cov f g=∑ i,D f i*cov (H i) g := by
      have avg : E f=f 0+∑ i,D f i*E (H i) := by
        dsimp only [E]; conv_lhs => arg 2; ext k; rw [reconstruction f k]
        simp_rw [mul_add,mul_sum,sum_add_distrib,←sum_mul,unit,one_mul]
        rw [sum_comm]; congr 1; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro k _; ring
      have cross : E (fun k => f k*g k)=f 0*E g+∑ i,D f i*E (fun k => H i k*g k) := by
        have pt k : p k*(f k*g k)=f 0*(p k*g k)+∑ i,D f i*(p k*(H i k*g k)) := by
          conv_lhs => rw [reconstruction f k];
          rw [add_mul,mul_add,sum_mul,mul_sum]; congr 1
          · ring
          · apply sum_congr rfl; intro i _; ring
        dsimp only [E]; simp_rw [pt,sum_add_distrib,←mul_sum]
        congr 1; rw [sum_comm]; simp_rw [←mul_sum]
      dsimp only [cov]; rw [avg,cross]
      simp_rw [add_mul,sum_mul,mul_sub,sum_sub_distrib,mul_assoc]; ring
    have comm a b : cov a b=cov b a := by
      dsimp only [cov]; rw [mul_comm (E a)]; congr 1; congr 1; funext x; ring
    rw [half]; apply sum_congr rfl; intro i _
    rw [comm,half,mul_sum]; apply sum_congr rfl; intro j _; rw [comm (H j) (H i)]; ring
  have dx i : D X i=1 := by simp [D,X]
  have wsum j : w j=∑ i,K i j := by
    have e := bil X (H j); have id i : D (H j) i=if i=j then 1 else 0 := by
      dsimp only [D,H]; by_cases eq : i=j; · subst i; simp
      have h : j.val≠i.val := fun e => eq (Fin.ext e.symm)
      simp [eq,Fin.succ]; split_ifs <;> norm_num <;> omega
    simp_rw [dx,id,one_mul,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at e; exact e
  refine ⟨positive,fun f => ?_,?_⟩
  · rw [bil,sum_comm]; simp_rw [dx,one_mul,←mul_sum,wsum]; apply sum_congr rfl; intro j _; ring
  intro f
  have weight : (∑ i,w i*(D f i)^2)=∑ i,∑ j,K i j*(D f i)^2 := by
    simp_rw [wsum,sum_mul]; apply sum_congr rfl; intro i _; apply sum_congr rfl
    intro j _; rw [sym]
  have gap : (∑ i,w i*(D f i)^2)-cov f f=(∑ i,∑ j,K i j*(D f i-D f j)^2)/2 := by
    have t i j : K i j*(D f i-D f j)^2=K i j*(D f i)^2+K j i*(D f j)^2-2*(D f i*D f j*K i j) := by
      rw [sym j i]; ring
    simp_rw [t,sum_sub_distrib,sum_add_distrib,←mul_sum]
    rw [sum_comm (f := fun i j => K j i*(D f j)^2),←weight,←bil]; ring
  refine ⟨gap,⟨?_,?_⟩⟩
  · intro eq; have zero : (∑ i,∑ j,K i j*(D f i-D f j)^2)=0 := by linarith only [eq,gap]
    have nn i j := mul_nonneg (positive i j).le (sq_nonneg (D f i-D f j))
    have same i j : D f i=D f j := by
      have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nn i j)).mp
        zero i (mem_univ _)
      have b := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp a j (mem_univ _)
      have c := (mul_eq_zero.mp b).resolve_left (positive i j).ne'; nlinarith only [c]
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨f 0,0,fun k => by simpa [h] using reconstruction f k⟩
    | inr h =>
      let j := Classical.choice h; refine ⟨f 0,D f j,fun k => ?_⟩
      have x := reconstruction X k; simp only [dx,mul_one] at x
      rw [reconstruction f k]
      simp_rw [same _ j,←sum_mul,←show (∑ i,H i k)=X k by simpa [X] using x.symm]; ring
  · rintro ⟨a,b,val⟩; have slopes i : D f i=b := by dsimp only [D]; rw [val,val]; simp [X]; ring
    have zero : (∑ i,∑ j,K i j*(D f i-D f j)^2)=0 := by simp [slopes]
    linarith only [gap,zero]

end MathlibExt.Probability
