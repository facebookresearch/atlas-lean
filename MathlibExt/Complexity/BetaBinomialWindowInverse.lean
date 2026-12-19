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

/-- **Four interior beta-binomial bins expose the hidden panel size except at one shape.**
Take a beta-binomial count with panel size $n\ge5$ and positive beta shapes $a,b$.
Only counts one through four are retained, and the rejection probability is unknown.
The successive bin ratios, multiplied by two, three and four, are
$(n-j)(a+j)/(n+b-1-j)$ for $j=1,2,3$. The ratios identify both shapes. They identify
$n$ as well unless $b=1$, where every admissible size has exactly the same readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31, p. 239, compares count-layer sampling with a uniform
mixture of Bernoulli biases. The four-bin calibration with an unknown beta mixing law and
unknown panel size is proved here. -/
theorem beta_binomial_window_inverse (n : ℕ) (hn : 5 ≤ n) (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    let Y := fun (N : ℕ) (A B j : ℝ) => ((N:ℝ)-j)*(A+j)/(N+B-1-j)
    let raw := fun N A B => let r := Y N A B
      (![1,r 1/2,r 1*r 2/6,r 1*r 2*r 3/24] : Fin 4 → ℝ)
    let H := fun N A B i => raw N A B i/(∑ j,raw N A B j)
    ∀ m : ℕ,5≤m → ∀ A B : ℝ,0<A → 0<B →
      ((∀ j∈({1,2,3}:Finset ℝ),Y m A B j=Y n a b j) ↔ A=a ∧ B=b ∧ (n=m ∨ b=1)) ∧
        (H m A B=H n a b ↔ A=a ∧ B=b ∧ (n=m ∨ b=1)) := by
  intro Y raw H m hm A B pA pB
  let c := (n:ℝ)+b-1; let C := (m:ℝ)+B-1
  let u := a+b-1; let U := A+B-1
  let w := (1-b)*(c+a); let W := (1-B)*(C+A)
  have nn : (5:ℝ)≤n := by exact_mod_cast hn
  have mm : (5:ℝ)≤m := by exact_mod_cast hm
  have nc : 3<c := by dsimp only [c]; linarith only [nn,pb]
  have nC : 3<C := by dsimp only [C]; linarith only [mm,pB]
  have expand (N : ℕ) (a b j : ℝ) (h : (N:ℝ)+b-1-j≠0) :
      Y N a b j=j+(a+b-1)+(1-b)*(N+b-1+a)/(N+b-1-j) := by dsimp only [Y]; field_simp; ring
  have positive j (hj : j∈({1,2,3}:Finset ℝ)) : j<c ∧ j<C := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> constructor <;> linarith
  have ratios : (∀ j∈({1,2,3}:Finset ℝ),Y m A B j=Y n a b j) ↔ A=a ∧ B=b ∧ (n=m ∨ b=1) := by
    constructor
    · intro data
      have poly j (hj : j∈({1,2,3}:Finset ℝ)) : (U-u)*(C-j)*(c-j)+W*(c-j)-w*(C-j)=0 := by
        obtain ⟨lc,hc⟩ := positive j hj; have v := data j hj
        rw [expand m A B j (sub_ne_zero.mpr hc.ne'),expand n a b j (sub_ne_zero.mpr lc.ne')] at v
        change j+U+W/(C-j)=j+u+w/(c-j) at v
        field_simp [(sub_pos.mpr hc).ne',(sub_pos.mpr lc).ne'] at v; linear_combination v
      have h1 := poly 1 (by simp); have h2 := poly 2 (by simp); have h3 := poly 3 (by simp)
      have uu : U=u := by linear_combination (h3-2*h2+h1)/2
      rw [uu,sub_self,zero_mul,zero_mul,zero_add] at h1 h2
      have ww : W=w := by linear_combination h1-h2
      have cc : w*(c-C)=0 := by rw [ww] at h1; linear_combination h1
      rcases mul_eq_zero.mp cc with zero|same
      · have b1 : b=1 := by
          have non := (mul_eq_zero.mp zero).resolve_right (by
            dsimp only [c]; linarith only [nn,pa,pb])
          linarith only [non]
        have zB : W=0 := ww.trans zero
        have B1 : B=1 := by
          have non := (mul_eq_zero.mp zB).resolve_right (by
            dsimp only [C]; linarith only [mm,pA,pB])
          linarith only [non]
        exact ⟨by dsimp only [U,u] at uu; linarith only [b1,B1,uu],B1.trans b1.symm,Or.inr b1⟩
      · have cp := sub_eq_zero.mp same
        have fact : (B-b)*(c+a+1-B)=0 := by
          dsimp only [W,w] at ww; rw [←cp] at ww; dsimp only [U,u] at uu
          linear_combination (1-B)*uu-ww
        have pp' : 0<c+a+1-B := by rw [cp]; dsimp only [C]; linarith only [mm,pa]
        have Bb := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right pp'.ne')
        have Aa : A=a := by dsimp only [U,u] at uu; linarith only [Bb,uu]
        refine ⟨Aa,Bb,Or.inl ?_⟩; dsimp only [c,C] at cp
        have e : (n:ℝ)=m := by linarith only [cp,Bb]
        exact_mod_cast e
    · rintro ⟨rfl,rfl,rfl|rfl⟩; · exact fun _ _ => rfl
      intro j hj; obtain ⟨lo,hi⟩ := positive j hj
      rw [expand _ _ _ _ (sub_ne_zero.mpr hi.ne'),expand _ _ _ _ (sub_ne_zero.mpr lo.ne')]; ring
  have pos N (hn : 5≤N) A B (a : 0<A) (b : 0<B) (j : ℝ) (lo : 1≤j) (hi : j≤3) :
      0<Y N A B j := by
    have n : (5:ℝ)≤(N:ℕ) := by exact_mod_cast hn
    exact div_pos (mul_pos (by linarith only [n,hi]) (by linarith only [lo,a]))
      (by linarith only [n,b,hi])
  have den (N : ℕ) (hn : 5≤N) (A B : ℝ) (a : 0<A) (b : 0<B) : 0<∑ j,raw N A B j := by
    have h1 := pos N hn A B a b 1 (by norm_num) (by norm_num)
    have h2 := pos N hn A B a b 2 (by norm_num) (by norm_num)
    have h3 := pos N hn A B a b 3 (by norm_num) (by norm_num)
    dsimp only [raw]; norm_num [Fin.sum_univ_succ]; positivity
  refine ⟨ratios,⟨fun eq => ratios.mp ?_,fun ans => ?_⟩⟩
  · have pr := den _ hn _ _ pa pb; have pq := den _ hm _ _ pA pB
    have cells i := (div_eq_div_iff pq.ne' pr.ne').mp (congrFun eq i)
    have z := cells 0; change 1*_ = 1*_ at z; simp only [one_mul] at z
    have same i : raw m A B i=raw n a b i := by
      apply mul_right_cancel₀ pr.ne'; have v := cells i; rwa [←z] at v
    have e1 := same 1; change Y m A B 1/2=Y n a b 1/2 at e1
    have e2 := same 2; change Y m A B 1*Y m A B 2/6=Y n a b 1*Y n a b 2/6 at e2
    have e3 := same 3
    change Y m A B 1*Y m A B 2*Y m A B 3/24=Y n a b 1*Y n a b 2*Y n a b 3/24 at e3
    have u : Y m A B 1=Y n a b 1 := by linarith only [e1]
    have p1 := pos n hn a b pa pb 1 (by norm_num) (by norm_num)
    have p2 := pos n hn a b pa pb 2 (by norm_num) (by norm_num)
    rw [u] at e2 e3; have v : Y m A B 2=Y n a b 2 := by
      apply mul_left_cancel₀ p1.ne'; linarith only [e2]
    rw [v] at e3; intro j hj; simp only [mem_insert,mem_singleton] at hj; rcases hj with rfl|rfl|rfl
    · exact u
    · exact v
    · apply mul_left_cancel₀ (mul_pos p1 p2).ne'; linarith only [e3]
  · have f := ratios.mpr ans; have equal : raw m A B=raw n a b := by
      dsimp only [raw]; rw [f 1 (by simp),f 2 (by simp),f 3 (by simp)]
    dsimp only [H]; rw [equal]

end MathlibExt.Probability
