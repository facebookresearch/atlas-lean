/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Four one-label omissions have a precise boundary for half-agreement couplings.**
On four named labels, variable $i$ is forbidden its own label. A simultaneous coupling
with every pair agreeing with probability at least one half exists exactly when each allowed
entry of the four marginal laws is at least one quarter. At this boundary all six pair
constraints act simultaneously. The construction assigns the excess of each off-diagonal
entry above a quarter to the corresponding exceptional report in a three-against-one row.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks about total variation of finite laws.
The four-law simultaneous agreement boundary is proved here. -/
theorem four_omitted_label_coupling (p : Fin 4 → Fin 4 → ℝ) (unit : ∀ i, ∑ j, p i j = 1)
    (diag : ∀ i, p i i = 0) :
    let atom := fun (w : (Fin 4 → Fin 4) → ℝ) (f : (Fin 4 → Fin 4) → Prop) [DecidablePred f] =>
      ∑ x,if f x then w x else 0
    (∃ w : (Fin 4 → Fin 4) → ℝ,(∀ x,0≤w x) ∧ (∑ x,w x)=1 ∧
      (∀ x,0<w x → ∀ i,x i≠i) ∧ (∀ i j,atom w (fun x => x i=j)=p i j) ∧
      ∀ i j,i≠j → 1/2≤atom w (fun x => x i=x j)) ↔ ∀ i j,i≠j → 1/4≤p i j := by
  classical
  intro atom
  let tag := fun (x : Fin 4 → Fin 4) (j : Fin 4) => ∀ i,i≠j → x i=j
  let pair := fun (x : Fin 4 → Fin 4) (i j : Fin 4) => if x i=x j then (1:ℕ) else 0
  let score := fun x => pair x 0 1+pair x 0 2+pair x 0 3+pair x 1 2+pair x 1 3+pair x 2 3
  have parts (a b : Fin 4) : ∀ c d : Fin 4,
      let x := (![a,b,c,d] : Fin 4 → Fin 4)
      (∀ i,x i≠i) → score x≤3 ∧ (score x=3 → ∀ i j,i≠j →
        (if x i=x j then (1:ℕ) else 0)+(if tag x i then 1 else 0)+
        (if tag x j then 1 else 0)=1) := by
    fin_cases a <;> fin_cases b <;> decide
  have scores (x : Fin 4 → Fin 4) (ok : ∀ i,x i≠i) : score x≤3 ∧ (score x=3 → ∀ i j,i≠j →
      (if x i=x j then (1:ℕ) else 0)+(if tag x i then 1 else 0)+
        (if tag x j then 1 else 0)=1) := by
    have vector : (![x 0,x 1,x 2,x 3] : Fin 4 → Fin 4)=x := by funext i; fin_cases i <;> rfl
    have h := parts (x 0) (x 1) (x 2) (x 3); dsimp only at h; rw [vector] at h; exact h ok
  constructor
  · rintro ⟨w,pw,total,forbid,rows,links⟩
    let E := fun (f : (Fin 4 → Fin 4) → ℝ) => ∑ x,w x*f x
    have linear (f g : (Fin 4 → Fin 4) → ℝ) : E (fun x => f x+g x)=E f+E g := by
      simp [E,mul_add,sum_add_distrib]
    have counts i j (ne : i≠j) : 1/2≤E (fun x => (pair x i j:ℝ)) := by
      simpa [pair,E,atom,mul_ite] using links i j ne
    let e := fun i j => E (fun x => (pair x i j:ℝ))
    have formula : E (fun x => (score x:ℝ))=e 0 1+e 0 2+e 0 3+e 1 2+e 1 3+e 2 3 := by
      dsimp only [score,e]; push_cast; simp_rw [linear]
    have gap x : 0≤w x*(3-(score x:ℝ)) := by
      rcases (pw x).eq_or_lt with e|e
      · rw [←e,zero_mul]
      · apply mul_nonneg e.le; exact sub_nonneg.mpr (by exact_mod_cast (scores x (forbid x e)).1)
    have upper : E (fun x => (score x:ℝ))≤3 := by
      have G := sum_nonneg (s := univ) fun x _ => gap x
      simp_rw [mul_sub] at G; rw [sum_sub_distrib,←sum_mul,total] at G
      change _≤1*3-E _ at G; linarith only [G]
    have all : e 0 1=1/2 ∧ e 0 2=1/2 ∧ e 0 3=1/2 ∧ e 1 2=1/2 ∧ e 1 3=1/2 ∧ e 2 3=1/2 := by
      rw [formula] at upper
      have a : 1/2≤e 0 1 := counts _ _ (by decide); have b : 1/2≤e 0 2 := counts _ _ (by decide)
      have c : 1/2≤e 0 3 := counts _ _ (by decide); have d : 1/2≤e 1 2 := counts _ _ (by decide)
      have f : 1/2≤e 1 3 := counts _ _ (by decide); have g : 1/2≤e 2 3 := counts _ _ (by decide)
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
    have expected : E (fun x => (score x:ℝ))=3 := by
      rw [formula,all.1,all.2.1,all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2]; norm_num
    have zero : ∑ x,w x*(3-(score x:ℝ))=0 := by
      simp_rw [mul_sub]; rw [sum_sub_distrib,←sum_mul,total]; change 1*3-E _=0; rw [expected]; ring
    have contact x (h : 0<w x) : score x=3 := by
      have le := single_le_sum (s := univ) (fun y _ => gap y) (mem_univ x); rw [zero] at le
      have z := nonpos_of_mul_nonpos_right le h
      have b : (score x:ℝ)≤3 := by exact_mod_cast (scores x (forbid x h)).1
      exact_mod_cast (show (score x:ℝ)=3 by linarith only [z,b])
    let S := fun i => atom w (fun x => tag x i)
    have edge i j (ne : i≠j) (value : e i j=1/2) : S i+S j=1/2 := by
      have per x : w x*(if x i=x j then 1 else 0)+w x*(if tag x i then 1 else 0)+
          w x*(if tag x j then 1 else 0)=w x := by
        rcases (pw x).eq_or_lt with e|e
        · rw [←e]; ring
        · have h := (scores x (forbid x e)).2 (contact _ e) i j ne
          have cast : (if x i=x j then (1:ℝ) else 0)+(if tag x i then 1 else 0)+
              (if tag x j then 1 else 0)=1 := by exact_mod_cast h
          linear_combination w x*cast
      have sum := sum_congr rfl fun x (_ : x∈(univ:Finset (Fin 4 → Fin 4))) => per x
      rw [sum_add_distrib,sum_add_distrib,total] at sum; simp only [mul_ite,mul_one,mul_zero] at sum
      change atom w _+S i+S j=1 at sum
      have same : atom w (fun x => x i=x j)=1/2 := by simpa [e,E,pair,atom,mul_ite] using value
      rw [same] at sum; linarith only [sum]
    have flat i : S i=1/4 := by
      have s1 := edge 0 1 (by decide) all.1; have s2 := edge 0 2 (by decide) all.2.1
      have s3 := edge 1 2 (by decide) all.2.2.2.1; have s4 := edge 0 3 (by decide) all.2.2.1
      have v0 : S 0=1/4 := by linarith only [s1,s2,s3]
      fin_cases i
      · exact v0
      · exact (show S 1=1/4 by linarith only [s1,v0])
      · exact (show S 2=1/4 by linarith only [s2,v0])
      · exact (show S 3=1/4 by linarith only [s4,v0])
    intro i j neq; rw [←flat j,←rows i j]; apply sum_le_sum; intro x _
    change (if tag x j then w x else 0)≤(if x i=j then w x else 0)
    by_cases h : tag x j
    · simp only [ite_eq_left h,ite_eq_left (h i neq),le_refl]
    · rw [ite_eq_right h]; split_ifs <;> first | exact pw x | rfl
  · intro floor; let v := fun i j => if i=j then 0 else p i j-1/4
    let f := fun (a b i : Fin 4) => if i=a then b else a
    let w := fun x : Fin 4 → Fin 4 => ∑ a,∑ b,if x=f a b then v a b else 0
    have non a b : 0≤v a b := by
      dsimp only [v]; split_ifs with h; exacts [le_rfl,sub_nonneg.mpr (floor a b h)]
    have total a : ∑ b,v a b=1/4 := by
      have e := unit a; rw [Fin.sum_univ_four] at e ⊢
      fin_cases a <;> norm_num [v,diag] at e ⊢ <;> linarith only [e]
    have eval (g : (Fin 4 → Fin 4) → ℝ) : (∑ x,w x*g x)=∑ a,∑ b,v a b*g (f a b) := by
      dsimp only [w]; simp_rw [sum_mul,ite_mul,zero_mul]; rw [sum_comm]; apply sum_congr rfl
      intro a _; rw [sum_comm]; simp
    have event (g : (Fin 4 → Fin 4) → Prop) [DecidablePred g] :
        atom w g=∑ a,∑ b,if g (f a b) then v a b else 0 := by
      simpa [atom,mul_ite] using eval (fun x => if g x then 1 else 0)
    refine ⟨w,fun x => sum_nonneg fun a _ => sum_nonneg fun b _ => by
      split_ifs <;> simp [non],?_,?_,?_,?_⟩
    · have e := eval (fun _ => 1); simpa [total] using e
    · intro x hx i eq; have z : w x=0 := by
        apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; split_ifs with e
        · subst x; dsimp only [f] at eq; split_ifs at eq with h <;> simp_all [v]
        · rfl
      exact hx.ne' z
    · intro i j; rw [event]; by_cases eq : i=j
      · subst j; rw [diag]; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
        by_cases eq : i=a
        · subst a; by_cases h : i=b <;> simp [f,v,h,Ne.symm]
        · simp [f,eq,Ne.symm eq]
      · have inner a : (∑ b,if f a b i=j then v a b else 0)=
            (if i=a then v i j else 0)+(if a=j then 1/4 else 0) := by
          by_cases z : i=a
          · subst a; simp [f,eq]
          · dsimp only [f]; simp [z,total,Finset.sum_ite_irrel]
        simp_rw [inner,sum_add_distrib]; simp [v,eq]
    · intro i j ne; rw [event]; have inner a : (∑ b,if f a b i=f a b j then v a b else 0)=
          if i=a ∨ j=a then 0 else 1/4 := by
        by_cases h : i=a
        · subst a; simp [f,Ne.symm ne,v]
        · by_cases k : j=a
          · subst a; simp [f,h,v]
          · simp [f,h,k,total]
      simp_rw [inner]; rw [Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num

end MathlibExt.Probability
