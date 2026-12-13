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
open Set

private theorem twoModeNames (a b u v A B U V : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pA : 0 < A) (pB : 0 < B) (eq : ∀ k : Fin 4,
      a*u^k.val+b*v^k.val=A*U^k.val+B*V^k.val) :
    (u=v ∧ U=u ∧ V=u ∧ a+b=A+B) ∨
      (u≠v ∧ ((u=U ∧ v=V ∧ a=A ∧ b=B) ∨ (u=V ∧ v=U ∧ a=B ∧ b=A))) := by
  have z := eq 0; have t := eq 1; have s := eq 2; have q := eq 3
  change a*u^0+b*v^0=A*U^0+B*V^0 at z; simp only [pow_zero,mul_one] at z
  change a*u^1+b*v^1=A*U^1+B*V^1 at t; simp only [pow_one] at t
  change a*u^2+b*v^2=A*U^2+B*V^2 at s; change a*u^3+b*v^3=A*U^3+B*V^3 at q
  by_cases e : u=v
  · subst v; have m : A*(U-u)^2+B*(V-u)^2=0 := by linear_combination -s+2*u*t-u^2*z
    have n := mul_nonneg pA.le (sq_nonneg (U-u)); have l := mul_nonneg pB.le (sq_nonneg (V-u))
    have f := (mul_eq_zero.mp (show A*(U-u)^2=0 by linarith only [m,n,l])).resolve_left pA.ne'
    have g := (mul_eq_zero.mp (show B*(V-u)^2=0 by linarith only [m,n,l])).resolve_left pB.ne'
    exact Or.inl ⟨rfl,by nlinarith only [f],by nlinarith only [g],z⟩
  · have ur : (u-U)*(u-V)=0 := by
      apply mul_left_cancel₀ (mul_ne_zero pa.ne' (sub_ne_zero.mpr e))
      linear_combination q-(U+V+v)*s+(U*V+v*(U+V))*t-v*U*V*z
    have vr : (v-U)*(v-V)=0 := by
      apply mul_left_cancel₀ (mul_ne_zero pb.ne' (sub_ne_zero.mpr (Ne.symm e)))
      linear_combination q-(U+V+u)*s+(U*V+u*(U+V))*t-u*U*V*z
    refine Or.inr ⟨e,?_⟩
    rcases mul_eq_zero.mp ur with U1|U1 <;> rcases mul_eq_zero.mp vr with V1|V1
    · exfalso; apply e; linarith only [U1,V1]
    · have Ue := sub_eq_zero.mp U1; have Ve := sub_eq_zero.mp V1; subst U; subst V
      have aA := mul_right_cancel₀ (sub_ne_zero.mpr e)
        (show a*(u-v)=A*(u-v) by linear_combination t-v*z)
      exact Or.inl ⟨rfl,rfl,aA,by linarith only [z,aA]⟩
    · have Ve := sub_eq_zero.mp U1; have Ue := sub_eq_zero.mp V1; subst U; subst V
      have aB := mul_right_cancel₀ (sub_ne_zero.mpr e)
        (show a*(u-v)=B*(u-v) by linear_combination t-v*z)
      exact Or.inr ⟨rfl,rfl,aB,by linarith only [z,aB]⟩
    · exfalso; apply e; linarith only [U1,V1]

/-- **Four rejection depths identify two routed sources despite separate gains for every name.**
Name the source more often selected to supply the first label, so its unknown routing chance
lies strictly between one half and one. At any common nonnegative integer starting depth,
observe four consecutive accepted-first-label counters: to be accepted, every later independent
draw from the opposite source must avoid that label. Allow an arbitrary strictly positive gain
for each label. If at least one label has different probabilities in the two sources, the four
profiles fix both oriented source laws, the routing bias, and every label gain. The argument
applies on any index set to real label probabilities strictly between zero and one without a
sum constraint. Four bins are per label, not four joint histograms that must be normalized.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product law for independent
sampling. The asymmetric route calibration from rejection-depth bins is proved here. -/
theorem routed_discordance_depth_inverse {I : Type*} (p q P Q g G : I → ℝ) (w W : ℝ) (n : ℕ)
    (one : ∀ i, p i ∈ Ioo (0 : ℝ) 1 ∧ q i ∈ Ioo (0 : ℝ) 1 ∧ 0 < g i)
    (two : ∀ i, P i ∈ Ioo (0 : ℝ) 1 ∧ Q i ∈ Ioo (0 : ℝ) 1 ∧ 0 < G i)
    (pw : w ∈ Ioo (1 / 2 : ℝ) 1) (pW : W ∈ Ioo (1 / 2 : ℝ) 1) (sep : ∃ i, p i ≠ q i) :
    let f := fun a b t s (i : I) k => t i*(s*a i*(1-b i)^k+(1-s)*b i*(1-a i)^k)
    (∀ i (j : Fin 4),f p q g w i (n+j.val)=f P Q G W i (n+j.val)) ↔
      p=P ∧ q=Q ∧ g=G ∧ w=W := by
  intro f; constructor
  · intro obs; have posw : 0<w := by linarith only [pw.1]
    have posW : 0<W := by linarith only [pW.1]
    have fix i : p i=P i ∧ q i=Q i ∧ g i=G i ∧ (p i=q i ∨ w=W) := by
      obtain ⟨h,k,pg⟩ := one i; obtain ⟨H,K,pG⟩ := two i
      have hp := sub_pos.mpr h.2; have hq := sub_pos.mpr k.2
      have HP := sub_pos.mpr H.2; have HQ := sub_pos.mpr K.2
      let a := g i*w*p i*(1-q i)^n; let b := g i*(1-w)*q i*(1-p i)^n
      let A := G i*W*P i*(1-Q i)^n; let B := G i*(1-W)*Q i*(1-P i)^n
      have pos (g w x v : ℝ) (pg : 0<g) (pw : 0<w) (px : 0<x) (pv : 0<v) :
          0<g*w*x*v^n := mul_pos (mul_pos (mul_pos pg pw) px) (pow_pos pv _)
      have m := twoModeNames a b (1-q i) (1-p i) A B (1-Q i) (1-P i)
        (pos _ _ _ _ pg posw h.1 hq) (pos _ _ _ _ pg (sub_pos.mpr pw.2) k.1 hp)
        (pos _ _ _ _ pG posW H.1 HQ) (pos _ _ _ _ pG (sub_pos.mpr pW.2) K.1 HP) (by
          intro j; have e := obs i j; dsimp only [f] at e; simp_rw [pow_add] at e
          dsimp only [a,b,A,B]; linear_combination e)
      rcases m with ⟨u,v,t,z⟩|⟨_,r|r⟩
      · have x : q i=p i := by linarith only [u]
        have y : Q i=p i := by linarith only [u,v]
        have j : P i=p i := by linarith only [u,t]
        refine ⟨j.symm,x.trans y.symm,?_,Or.inl x.symm⟩
        dsimp only [a,b,A,B] at z; rw [x,y,j] at z
        apply mul_right_cancel₀ (mul_pos h.1 (pow_pos hp n)).ne'; linear_combination z
      · obtain ⟨v,t,eq,eq'⟩ := r; have x : q i=Q i := by linarith only [v]
        have y : p i=P i := by linarith only [t]
        dsimp only [a,b,A,B] at eq eq'; rw [←x,←y] at eq eq'
        have l := mul_right_cancel₀ h.1.ne' (mul_right_cancel₀ (pow_pos hq n).ne' eq)
        have h := mul_right_cancel₀ k.1.ne' (mul_right_cancel₀ (pow_pos hp n).ne' eq')
        have gg : g i=G i := by linarith only [l,h]
        rw [←gg] at l; exact ⟨y,x,gg,Or.inr (mul_left_cancel₀ pg.ne' l)⟩
      · obtain ⟨v,t,eq,eq'⟩ := r; have x : q i=P i := by linarith only [v]
        have y : p i=Q i := by linarith only [t]
        dsimp only [a,b,A,B] at eq eq'; rw [←x,←y] at eq eq'
        have l := mul_right_cancel₀ h.1.ne' (mul_right_cancel₀ (pow_pos hq n).ne' eq)
        have h := mul_right_cancel₀ k.1.ne' (mul_right_cancel₀ (pow_pos hp n).ne' eq')
        have gg : G i=g i := by linarith only [l,h]
        rw [gg] at l; have z := mul_left_cancel₀ pg.ne' l; exfalso; linarith only [pw.1,pW.1,z]
    obtain ⟨i,ne⟩ := sep
    exact ⟨funext fun i => (fix i).1,funext fun i => (fix i).2.1,funext fun i => (fix i).2.2.1,
      ((fix i).2.2.2).resolve_left ne⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ i j; rfl

end MathlibExt.Probability
