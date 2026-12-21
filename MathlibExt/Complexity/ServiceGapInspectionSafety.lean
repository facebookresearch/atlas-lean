/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Protecting every inspection tail when shortening service gaps requires treating long gaps.**
Take a finite menu of positive integer gap lengths $d$, shortening chances $h\in[0,1]$ with
$h=0$ on gaps of length one, and nonnegative event weights $w$. Call the policy safe when, for
all weights and every depth $k$,
$\bigl(\sum w h\bigr)\bigl(\sum w\,(d-k)^+\bigr)\le\bigl(\sum w d\bigr)\bigl(\sum_{d>k} w h\bigr)$.
The policy is safe exactly when, for each two lengths $a<b$, $a h(b)\ge (b-a)h(a)$. A violation
is visible with just those two lengths and arbitrarily little long-gap mass, even though
$\sum w d-\sum w h$ stays positive. On an unbounded menu containing every positive integer only
the policy that shortens nothing passes the pairwise test.

Read as a renewal model, with gaps drawn independently by their weights, one slot removed with
chance $h$, and an observer arriving at a uniformly sampled slot, the safety inequality says that
the policy never raises the chance of more than $k$ slots remaining; the theorem proves the
algebraic statement, not this link to the sampled slot.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides independent finite choices for the gap
and shortening rule. The inspection-safety criterion is derived here. -/
theorem service_gap_inspection_safety :
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ) (h : I → ℝ),
      (∀ i,0<d i) → (∀ i,h i∈Set.Icc (0:ℝ) 1) → (∀ i,d i=1 → h i=0) →
      let safe := ∀ (w : I → ℝ), (∀ i,0≤w i) → ∀ k : ℕ,
        (∑ i,w i*h i)*(∑ j,w j*((d j-k:ℕ):ℝ)) ≤
          (∑ i,w i*d i)*(∑ j,if k<d j then w j*h j else 0)
      (safe ↔ ∀ i j,d i<d j → h i*((d j-d i:ℕ):ℝ)≤(d i:ℝ)*h j) ∧
      (∀ i j,d i<d j → (d i:ℝ)*h j<h i*((d j-d i:ℕ):ℝ) → ∀ e>0,
        ∃ z∈Set.Ioo (0:ℝ) e,
          let w := fun x => (if x=i then (1:ℝ) else 0)+(if x=j then z else 0)
          0<(∑ x,w x*h x) ∧ (∑ x,w x*d x)-(∑ x,w x*h x)>0 ∧
            (∑ x,w x*d x)*(∑ x,if d i<d x then w x*h x else 0)<
            (∑ x,w x*h x)*(∑ x,w x*((d x-d i:ℕ):ℝ)))) ∧
      ∀ h : ℕ → ℝ,(∀ a, h a∈Set.Icc (0:ℝ) 1) →
        ((∀ a b,0<a → a<b → h a*((b-a:ℕ):ℝ)≤(a:ℝ)*h b) ↔ ∀ a,0<a → h a=0) := by
  classical
  constructor
  · intro I _ _ d h pd ph one safe
    have witness i j (ij : d i<d j) (viol : (d i:ℝ)*h j<h i*((d j-d i:ℕ):ℝ)) e (ep : 0<e) :
        ∃ z∈Set.Ioo (0:ℝ) e,
          let w := fun x => (if x=i then (1:ℝ) else 0)+(if x=j then z else 0)
          0<(∑ x,w x*h x) ∧ (∑ x,w x*d x)-(∑ x,w x*h x)>0 ∧
            (∑ x,w x*d x)*(∑ x,if d i<d x then w x*h x else 0)<
            (∑ x,w x*h x)*(∑ x,w x*((d x-d i:ℕ):ℝ)) := by
      let D := h i*((d j-d i:ℕ):ℝ)-(d i:ℝ)*h j
      have pp : 0<D := sub_pos.mpr viol
      let v := (d i:ℝ)*h j
      have nn : 0≤v := mul_nonneg (Nat.cast_nonneg _) (ph j).1
      let z := min (e/2) (D/(2*(1+v)))
      have zp : 0<z := lt_min (half_pos ep) (div_pos pp (by positivity))
      have ze : z<e := (min_le_left _ _).trans_lt (half_lt_self ep)
      have zD : z*v<D := by
        have zz := (le_div_iff₀ (by positivity : 0<2*(1+v))).mp (min_le_right (e/2) (D/(2*(1+v))))
        change z*(2*(1+v))≤D at zz; nlinarith only [zz,zp,mul_nonneg zp.le nn]
      let w := fun x => (if x=i then (1:ℝ) else 0)+(if x=j then z else 0)
      have eval (f : I → ℝ) : (∑ x,w x*f x)=f i+z*f j := by
        dsimp only [w]; simp [add_mul,ite_mul,sum_add_distrib]
      have lost : (∑ x,if d i<d x then w x*h x else 0)=z*h j := by
        calc _ = ∑ x,w x*(if d i<d x then h x else 0) := by simp only [mul_ite,mul_zero]
             _ = _ := by rw [eval]; simp [ij]
      have dp : 0<(d i:ℝ) := by exact_mod_cast pd i
      have a : 0<h i := by
        by_contra! no; linarith only [viol,mul_nonpos_of_nonpos_of_nonneg no
          (Nat.cast_nonneg (d j-d i)),mul_nonneg dp.le (ph j).1]
      have dia : 1<d i := by
        by_contra! lo
        have eq : d i=1 := by have dl := pd i; omega
        exact a.ne' (one i eq)
      have gain : 0<(d i:ℝ)-h i := by
        have di : (1:ℝ)<d i := by exact_mod_cast dia
        linarith only [di,(ph i).2]
      have pjd : 0≤(d j:ℝ)-h j := by
        have dj : (1:ℝ)≤d j := by exact_mod_cast pd j
        linarith only [dj,(ph j).2]
      refine ⟨z,⟨zp,ze⟩,?_⟩
      change 0<(∑ x,w x*h x) ∧ (∑ x,w x*d x)-(∑ x,w x*h x)>0 ∧
        (∑ x,w x*d x)*(∑ x,if d i<d x then w x*h x else 0)<
        (∑ x,w x*h x)*(∑ x,w x*((d x-d i:ℕ):ℝ))
      rw [eval (fun x => (d x:ℝ)),eval h,lost,eval (fun x => ((d x-d i:ℕ):ℝ))]
      simp only [Nat.sub_self,Nat.cast_zero,zero_add]
      refine ⟨add_pos_of_pos_of_nonneg a (mul_nonneg zp.le (ph j).1),?_,?_⟩
      · linarith only [gain,mul_nonneg zp.le pjd]
      · dsimp only [v,D] at zD; rw [Nat.cast_sub ij.le] at zD ⊢
        nlinarith only [mul_lt_mul_of_pos_left zD zp]
    refine ⟨⟨?_,?_⟩,witness⟩
    · intro all i j ij; by_contra! no
      obtain ⟨z,zp,_,_,bad⟩ := witness i j ij no 1 one_pos
      have ok := all (fun x => (if x=i then (1:ℝ) else 0)+(if x=j then z else 0))
        (fun x => add_nonneg (by split <;> norm_num) (by split <;> linarith only [zp.1])) (d i)
      exact (not_lt_of_ge ok) bad
    · intro pair w pw k
      let A := univ.filter fun x => d x≤k
      let B := univ.filter fun x => k<d x
      have part (f : I → ℝ) : (∑ x,f x)=(∑ x∈A,f x)+(∑ x∈B,f x) := by
        dsimp only [A,B]; rw [sum_filter,sum_filter,←sum_add_distrib]
        apply sum_congr rfl; intro x _; rcases le_or_gt (d x) k with le|lt
        · simp only [ite_eq_left le,ite_eq_right (not_lt.mpr le),add_zero]
        · simp only [ite_eq_left lt,ite_eq_right (not_le.mpr lt),zero_add]
      let T := ∑ x∈B,w x*((d x-k:ℕ):ℝ)
      let H := ∑ x∈B,w x*h x
      have cl : (∑ x,w x*((d x-k:ℕ):ℝ))=T := by
        rw [part]; have z : (∑ x∈A,w x*((d x-k:ℕ):ℝ))=0 := sum_eq_zero fun x hx => by
          have l := (mem_filter.mp hx).2; simp [Nat.sub_eq_zero_of_le l]
        rw [z,zero_add]
      have ch : (∑ x,if k<d x then w x*h x else 0)=H := (sum_filter ..).symm
      have nn := sum_nonneg (s:=B) fun x _ => mul_nonneg (pw x) (ph x).1
      have upper : T≤∑ x∈B,w x*d x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le (d x) k) (pw x)
      have cross : (∑ x∈A,w x*h x)*T≤(∑ x∈A,w x*d x)*H := by
        rw [sum_mul,sum_mul]; apply sum_le_sum; intro i hi; dsimp only [T,H]; rw [mul_sum,mul_sum]
        apply sum_le_sum; intro j hj
        have low : d i≤k := (mem_filter.mp hi).2; have high : k<d j := (mem_filter.mp hj).2
        have sm : ((d j-k:ℕ):ℝ)≤((d j-d i:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_left low (d j)
        have bound := (mul_le_mul_of_nonneg_left sm (ph i).1).trans (pair i j (low.trans_lt high))
        nlinarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg (pw i) (pw j))]
      rw [cl,ch,part (fun x => w x*h x),part (fun x => w x*(d x:ℝ))]
      have rest := mul_le_mul_of_nonneg_left upper nn
      dsimp only [H] at cross rest ⊢; nlinarith only [cross,rest]
  · intro h bound; constructor
    · intro pair a pa; by_contra! bad; have hp : 0<h a := lt_of_le_of_ne (bound a).1 (Ne.symm bad)
      obtain ⟨m,hm⟩ := exists_nat_gt ((a:ℝ)/h a)
      have positiveM : (0:ℝ)<m := (div_nonneg (Nat.cast_nonneg _) hp.le).trans_lt hm
      have pos : 0<m := by exact_mod_cast positiveM
      have v := pair a (a+m) pa (by omega); rw [Nat.add_sub_cancel_left] at v
      have gt := (div_lt_iff₀ hp).mp hm
      nlinarith only [v,gt,mul_le_mul_of_nonneg_left (bound (a+m)).2 (Nat.cast_nonneg a)]
    · intro z a b pa _; rw [z a pa,z b (by omega)]; simp

end MathlibExt.Probability
