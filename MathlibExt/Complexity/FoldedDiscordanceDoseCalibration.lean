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
open Finset Set

/-- **Four unoriented discordance readings recover two strata; three can alias.**
At each of four distinct positive doses choose between two strata with positive prevalence and
strictly ordered positive baseline odds. Conditional on the chosen stratum, multiply its odds by
the dose and draw two independent bits. Retain discordant pairs. The square root of their
stratum odds is $k(1+bt)/(1+at)$ with $a>b>0$ and $k>0$. Reporting the value plus its reciprocal
forgets the orientation separately at every dose. Four doses recover both ordered odds and the
prevalence factor, but two interior fits coincide at the first three integer doses and disagree
at the fourth.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The folded discordance-enrichment inverse is proved here. -/
theorem folded_discordance_dose_calibration :
    let R := fun a b k t : ℝ => k*(1+b*t)/(1+a*t)
    let F := fun a b k t => R a b k t+1/R a b k t
    (∀ a b k A B K : ℝ,0<b → b<a → 0<k → 0<B → B<A → 0<K →
      ∀ x : Fin 4 → ℝ,(∀ i,0<x i) → Function.Injective x →
      ((∀ i,F a b k (x i)=F A B K (x i)) ↔ a=A ∧ b=B ∧ k=K)) ∧
      (let f := F 3 1 (23/9); let g := F (95/244) (11/102) (391/244)
       f 1=g 1 ∧ f 2=g 2 ∧ f 3=g 3 ∧ f 4≠g 4) := by
  classical
  intro R F; refine ⟨?_,by norm_num⟩; intro a b k A B K pb ba pk pB BA pK x px ix
  have pa := pb.trans ba; have pA := pB.trans BA
  have pos a b k (pa : 0<a) (pb : 0<b) (pk : 0<k) t (pt : 0<t) : 0<R a b k t := by
    dsimp only [R]; positivity
  have dec a b k (pb : 0<b) (ba : b<a) (pk : 0<k) : StrictAntiOn (R a b k) (Ioi 0) := by
    intro s hs t ht st; have pa := pb.trans ba; change 0<s at hs; change 0<t at ht
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos (mul_pos pk (sub_pos.mpr ba)) (sub_pos.mpr st)]
  constructor
  · intro obs; let f := R a b k; let g := R A B K
    have fork i : f (x i)=g (x i) ∨ f (x i)*g (x i)=1 := by
      have l := obs i; change f (x i)+1/f (x i)=g (x i)+1/g (x i) at l
      let u := f (x i); let v := g (x i)
      have pu : u≠0 := (pos _ _ _ pa pb pk _ (px i)).ne'
      have pv : v≠0 := (pos _ _ _ pA pB pK _ (px i)).ne'
      have m := congrArg (·*(u*v)) l
      change (u+1/u)*(u*v)=(v+1/v)*(u*v) at m
      rw [add_mul,add_mul,show 1/u*(u*v)=v by field_simp,show 1/v*(u*v)=u by field_simp] at m
      rcases mul_eq_zero.mp (show (u-v)*(u*v-1)=0 by linear_combination m) with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    have desc i j (h : x i<x j) : f (x j)*g (x j)<f (x i)*g (x i) := by
      have e := dec _ _ _ pb ba pk (px i) (px j) h; have v := dec _ _ _ pB BA pK (px i) (px j) h
      exact (mul_lt_mul_of_pos_right e (pos _ _ _ pA pB pK _ (px j))).trans
        (mul_lt_mul_of_pos_left v (pos _ _ _ pa pb pk _ (px i)))
    have inj : Function.Injective (fun i => f (x i)*g (x i)) := by
      intro i j e; apply ix; rcases lt_trichotomy (x i) (x j) with h|h|h
      · exact ((desc _ _ h).ne' e).elim
      · exact h
      · exact ((desc _ _ h).ne e).elim
    have good i j l (ij : i≠j) (jl : j≠l) (il : i≠l) (hi : f (x i)=g (x i))
        (hj : f (x j)=g (x j)) (hl : f (x l)=g (x l)) : a=A ∧ b=B ∧ k=K := by
      let C := k-K; let S := k*(b+A)-K*(B+a); let T := k*b*A-K*B*a
      have poly i (h : f (x i)=g (x i)) : C+S*x i+T*(x i)^2=0 := by
        have e := (div_eq_div_iff (by have := px i; positivity) (by have := px i; positivity)).mp h
        dsimp only [C,S,T]; linear_combination e
      have line i j (n : i≠j) (u : f (x i)=g (x i)) (v : f (x j)=g (x j)) : S+T*(x i+x j)=0 := by
        have split : (x i-x j)*(S+T*(x i+x j))=0 := by
          linear_combination poly i u-poly j v
        exact (mul_eq_zero.mp split).resolve_left (sub_ne_zero.mpr (ix.ne n))
      have u := line i j ij hi hj; have v := line i l il hi hl
      have az := (mul_eq_zero.mp (show T*(x j-x l)=0 by linear_combination u-v)).resolve_right
        (sub_ne_zero.mpr (ix.ne jl))
      rw [az,zero_mul,add_zero] at u; have h := poly i hi
      rw [az,u,zero_mul,zero_mul,add_zero, add_zero] at h
      have e : k=K := sub_eq_zero.mp h; subst K
      dsimp only [S] at u; dsimp only [T] at az
      have s := mul_left_cancel₀ pk.ne' (sub_eq_zero.mp u)
      have t := mul_left_cancel₀ pk.ne' (show k*(b*A)=k*(B*a) by linear_combination az)
      have z := (mul_eq_zero.mp (show (a-b)*(b-B)=0 by linear_combination t-b*s)).resolve_left
        (sub_ne_zero.mpr ba.ne')
      exact ⟨by linarith only [s,z],sub_eq_zero.mp z,rfl⟩
    have two i j (ne : i≠j) : f (x i)=g (x i) ∨ f (x j)=g (x j) := by
      rcases fork i with h|h
      · exact Or.inl h
      · rcases fork j with h'|h'
        · exact Or.inr h'
        · exact (ne (inj (h.trans h'.symm))).elim
    by_cases h0 : f (x 0)=g (x 0)
    · by_cases h1 : f (x 1)=g (x 1)
      · rcases two 2 3 (by decide) with h|h <;>
          exact good _ _ _ (by decide) (by decide) (by decide) h0 h1 h
      · exact good 0 2 3 (by decide) (by decide) (by decide) h0 ((two 1 2
          (by decide)).resolve_left h1) ((two 1 3 (by decide)).resolve_left h1)
    · exact good 1 2 3 (by decide) (by decide) (by decide) ((two 0 1
        (by decide)).resolve_left h0) ((two 0 2 (by decide)).resolve_left h0) ((two 0 3
          (by decide)).resolve_left h0)
  · rintro ⟨rfl,rfl,rfl⟩ _; rfl

end MathlibExt.Probability
