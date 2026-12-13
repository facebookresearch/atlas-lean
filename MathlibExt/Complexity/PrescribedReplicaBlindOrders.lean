/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

private def copies (n : ℕ) (v : List ℝ) : List ℝ := Nat.rec [] (fun _ t => v++t) n
private noncomputable def moment (v : List ℝ) (s : ℝ) := (v.map fun x => x^s).sum

/-- **Positive finite laws can agree at exactly prescribed replica orders above one.**
For any finite set of integer orders above one there are two full-support lists of
probabilities on equally large alphabets whose power sums agree at precisely those
real orders above one. Their signed difference has a simple factor at each prescribed
order and everywhere else its sign is fixed by the product displayed below. For
integer orders the power sum is the probability of an all-equal independent sample.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about the chance of a collision between
two draws. The construction prescribing blind replica orders is proved here. -/
theorem prescribed_replica_blind_orders (S : Finset ℕ) (orders : ∀ i ∈ S, 1 < i) :
    let M := fun (v : List ℝ) (s : ℝ) => (v.map fun x => x^s).sum
    ∃ (p q : List ℝ) (z : ℝ),p.length=q.length ∧ (∀ x∈p,0<x) ∧ (∀ x∈q,0<x) ∧
      p.sum=1 ∧ q.sum=1 ∧ 0<z ∧
      (∀ s : ℝ,M p s-M q s=((2:ℝ)^s-1)*((2:ℝ)^s-2)*(∏ j∈S,((2:ℝ)^s-2^j))/z^s) ∧
      ∀ s : ℝ,(1<s ∧ M p s=M q s) ↔ ∃ j∈S,s=(j:ℝ) := by
  intro M
  have cat u v s : moment (u++v) s=moment u s+moment v s := by simp [moment]
  have scale (u : List ℝ) (b : ℝ) (pb : 0≤b) (pu : ∀ x∈u,0≤x) (s : ℝ) :
      moment (u.map (b*·)) s=b^s*moment u s := by
    induction u with
    | nil => simp [moment]
    | cons x xs ih =>
      have px := pu x (by simp); have ps : ∀ y∈xs,0≤y := fun y h => pu y (by simp [h])
      simp only [List.map_cons,moment,List.sum_cons] at ih ⊢
      rw [mul_rpow pb px,ih ps]; ring
  have copyMom n v s : moment (copies n v) s=n*moment v s := by
    induction n with
    | zero => simp [copies,moment]
    | succ n h => change moment (v++copies n v) s=_; rw [cat,h,Nat.cast_succ]; ring
  have copyPos n v (h : ∀ x∈v,0<x) : ∀ x∈copies n v,0<x := by
    induction n with
    | zero => simp [copies]
    | succ n ih => intro x hx; exact (List.mem_append.mp hx).elim (h x) (ih x)
  have raw (T : Finset ℕ) : ∃ u v : List ℝ,u≠[] ∧ (∀ x∈u,0<x) ∧ (∀ x∈v,0<x) ∧
      ∀ s : ℝ,moment u s-moment v s=((2:ℝ)^s-1)*(2^s-2)*(∏ j∈T,((2:ℝ)^s-2^j)) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨[4,1,1],[2,2,2],by decide,by simp,by simp,?_⟩
      intro s; simp [moment,show (4:ℝ)=2*2 by norm_num,mul_rpow (by norm_num : (0:ℝ)≤2)]; ring
    | insert j T hj ih =>
      obtain ⟨u,v,ne,pu,pv,h⟩ := ih; let m := 2^j
      have d (l : List ℝ) (p : ∀ x∈l,0<x) : ∀ x∈l.map ((2:ℝ)*·),0<x := by
        intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact mul_pos (by norm_num) (p _ hy)
      refine ⟨u.map (2*·)++copies m v,v.map (2*·)++copies m u,by simp [ne],
        fun x hx => (List.mem_append.mp hx).elim (d u pu x) (copyPos m v pv x),
        fun x hx => (List.mem_append.mp hx).elim (d v pv x) (copyPos m u pu x),?_⟩
      intro s; rw [cat,cat,scale _ _ (by norm_num) (fun x hx => (pu x hx).le),
        scale _ _ (by norm_num) (fun x hx => (pv x hx).le),copyMom,copyMom,prod_insert hj]
      dsimp only [m]; push_cast; linear_combination ((2:ℝ)^s-2^j)*(h s)
  obtain ⟨u,v,ne,pu,pv,e⟩ := raw S
  have sum1 l : moment l 1=l.sum := by simp [moment]
  have count l : moment l 0=l.length := by simp [moment]
  have su : u.sum=v.sum := by
    have h := e 1; simpa only [sum1,rpow_one,sub_self,mul_zero,zero_mul,sub_eq_zero] using h
  have len : u.length=v.length := by
    have h := e 0; simp only [count,rpow_zero,sub_self,zero_mul] at h
    exact_mod_cast sub_eq_zero.mp h
  let z := u.sum; have pz : 0<z := by
    change 0<u.sum; cases u with
    | nil => contradiction
    | cons x xs =>
      exact add_pos_of_pos_of_nonneg (pu x (by simp))
        (List.sum_nonneg fun y hy => (pu y (by simp [hy])).le)
  let norm := fun l : List ℝ => l.map ((1/z)*·)
  have positive l (p : ∀ x∈l,0<x) : ∀ x∈norm l,0<x := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact mul_pos (by positivity) (p y hy)
  have normM l (p : ∀ x∈l,0<x) s : moment (norm l) s=moment l s/z^s := by
    rw [show norm l=l.map ((1/z)*·) from rfl,scale _ _ (by positivity) (fun x hx => (p x hx).le),
      one_div,inv_rpow pz.le]; ring
  have mass l (p : ∀ x∈l,0<x) (m : l.sum=z) : (norm l).sum=1 := by
    rw [←sum1,normM _ p,sum1,m,rpow_one,div_self pz.ne']
  refine ⟨norm u,norm v,z,by simpa [norm] using len,positive _ pu,positive _ pv,
    mass _ pu rfl,mass _ pv su.symm,pz,?_,?_⟩
  · intro s; change moment _ s-moment _ s=_; rw [normM _ pu,normM _ pv,←sub_div,e]
  · intro s; by_cases hs : 1<s
    · rw [and_iff_right hs]; change moment _ s=moment _ s ↔ _
      rw [normM _ pu,normM _ pv,div_left_inj₀ (rpow_pos_of_pos pz s).ne',←sub_eq_zero,e]
      have gt : (2:ℝ)<2^s := by simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hs
      rw [mul_eq_zero,or_iff_right (mul_ne_zero (by linarith only [gt]) (sub_ne_zero.mpr gt.ne')),
        Finset.prod_eq_zero_iff]; apply exists_congr; intro j; apply and_congr_right; intro hj
      rw [sub_eq_zero,←rpow_natCast, rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num)]
    · simp only [hs,false_and,false_iff,not_exists,not_and]; intro j hj eq
      apply hs; rw [eq]; exact_mod_cast orders j hj

end MathlibExt.Probability
