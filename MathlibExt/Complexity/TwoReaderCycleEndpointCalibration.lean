/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Two uncalibrated endpoint readers identify a four-cycle law except on alternating rows.**
A hidden edge on four cyclic sites has a positive probability law on its initial site.
Two readers report one of its ends; they have unknown chances $p<q$ of using the other end,
both strictly between zero and one, and use the same orientation convention. Only their
four named marginals are known. If either pair of opposite initial masses differs, both
chances and all four masses are identified. On an alternating law every rival must also
alternate. Writing $a,b$ for its two original masses and $A,B$ for a rival's, the two
readings agree exactly when the sums are equal and the signed difference times each
reader bias agrees. No gain ratio is presumed known. The algebra permits arbitrary real
edge weights and chances, provided the rival reader chances are strictly ordered. The
regression realizes the alternating ambiguity with strictly positive normalized laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The
two-reader cyclic endpoint calibration is derived here. -/
theorem two_reader_cycle_endpoint_calibration (x X : Fin 4 → ℝ) (p q P Q : ℝ)
    (PQ : P < Q) :
    let read := fun (x : Fin 4 → ℝ) p i => (1-p)*x i+p*x (i+1)
    let alt := fun x : Fin 4 → ℝ => x 0=x 2 ∧ x 1=x 3
    let same := (∀ i,read x p i=read X P i) ∧ ∀ i,read x q i=read X Q i
    (¬alt x → (same ↔ x=X ∧ p=P ∧ q=Q)) ∧ (alt x → (same ↔ alt X ∧
      x 0+x 1=X 0+X 1 ∧ (1-2*p)*(x 0-x 1)=(1-2*P)*(X 0-X 1) ∧
      (1-2*q)*(x 0-x 1)=(1-2*Q)*(X 0-X 1))) := by
  intro read alt same
  let d := fun (x : Fin 4 → ℝ) i => x (i+1)-x i
  have col i (h : same) : (q-p)*d x i=(Q-P)*d X i := by
    have l := h.1 i; have r := h.2 i; dsimp only [read] at l r; dsimp only [d]
    linear_combination r-l
  have start i (h : same) : (Q-P)*(X i-x i)=(p*Q-q*P)*d x i := by
    have l := h.1 i; have c := col i h; dsimp only [read] at l; dsimp only [d] at c ⊢
    linear_combination -(Q-P)*l+P*c
  have across i (h : same) : (p*Q-q*P)*(d x (i+1)-d x i)=(q-p-Q+P)*d x i := by
    have l := start i h; have r := start (i+1) h; have c := col i h
    dsimp only [d] at l r c ⊢; linear_combination l-r-c
  constructor
  · intro live; constructor
    · intro h; let u := x 0-x 2; let v := x 1-x 3
      let a := p*Q-q*P; let b := q-p-Q+P
      have ueq : a*(-2*v)=b*(v-u) := by
        dsimp only [a,b,u,v]; have l := across 0 h; have r := across 2 h
        change _*(x 2-x 1-(x 1-x 0))=_*(x 1-x 0) at l
        change _*(x 0-x 3-(x 3-x 2))=_*(x 3-x 2) at r; linear_combination l-r
      have veq : a*(2*u)=b*(-u-v) := by
        dsimp only [a,b,u,v]; have l := across 1 h; have r := across 3 h
        change _*(x 3-x 2-(x 2-x 1))=_*(x 2-x 1) at l
        change _*(x 1-x 0-(x 0-x 3))=_*(x 0-x 3) at r; linear_combination l-r
      have energy : 0<u^2+v^2 := by
        by_contra! z; have l : u=0 := by nlinarith only [z,sq_nonneg v,sq_nonneg u]
        have r : v=0 := by nlinarith only [z,sq_nonneg u,sq_nonneg v]
        exact live ⟨sub_eq_zero.mp l,sub_eq_zero.mp r⟩
      have aa : a=0 := by
        apply mul_right_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) energy).ne'
        linear_combination -(u+v)*ueq+(u-v)*veq
      have xx : X=x := by
        funext i; have z := start i h; change _=a*_ at z; rw [aa,zero_mul,mul_eq_zero] at z
        exact sub_eq_zero.mp (z.resolve_left (sub_pos.mpr PQ).ne')
      subst X; obtain ⟨i,ne⟩ : ∃ i : Fin 4,d x i≠0 := by
        by_contra! h; have z0 := h 0; have z1 := h 1; have z2 := h 2
        change x 1-x 0=0 at z0; change x 2-x 1=0 at z1; change x 3-x 2=0 at z2
        exact live ⟨by linarith only [z0,z1],by linarith only [z1,z2]⟩
      have rates t T (e : read x t i=read x T i) : t=T := by
        apply mul_right_cancel₀ ne; dsimp only [d,read] at e ⊢; linear_combination e
      exact ⟨rfl,rates _ _ (h.1 i),rates _ _ (h.2 i)⟩
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨e,f⟩; constructor
    · intro h; have z i := start i h
      have w0 := z 0; have w2 := z 2; have w1 := z 1; have w3 := z 3
      change _*(X 0-x 0)=_*(x 1-x 0) at w0; change _*(X 2-x 2)=_*(x 3-x 2) at w2
      change _*(X 1-x 1)=_*(x 2-x 1) at w1; change _*(X 3-x 3)=_*(x 0-x 3) at w3
      rw [←e,←f] at w2; rw [←e] at w1; rw [←f] at w3
      have E : X 0=X 2 := by apply mul_left_cancel₀ (sub_pos.mpr PQ).ne'; linear_combination w0-w2
      have F : X 1=X 3 := by apply mul_left_cancel₀ (sub_pos.mpr PQ).ne'; linear_combination w1-w3
      have rows t T (l : ∀ i,read x t i=read X T i) : x 0+x 1=X 0+X 1 ∧
          (1-2*t)*(x 0-x 1)=(1-2*T)*(X 0-X 1) := by
        have l0 := l 0; have l1 := l 1
        change (1-t)*x 0+t*x 1=(1-T)*X 0+T*X 1 at l0
        change (1-t)*x 1+t*x 2=(1-T)*X 1+T*X 2 at l1; rw [←e,←E] at l1
        exact ⟨by linear_combination l0+l1,by linear_combination l0-l1⟩
      exact ⟨⟨E,F⟩,(rows _ _ h.1).1,(rows _ _ h.1).2,(rows _ _ h.2).2⟩
    · rintro ⟨⟨E,F⟩,s,a,b⟩
      have rows t T (r : (1-2*t)*(x 0-x 1)=(1-2*T)*(X 0-X 1)) i : read x t i=read X T i := by
        fin_cases i
        · change (1-t)*x 0+t*x 1=(1-T)*X 0+T*X 1; linear_combination (s+r)/2
        · change (1-t)*x 1+t*x 2=(1-T)*X 1+T*X 2; rw [←e,←E]; linear_combination (s-r)/2
        · change (1-t)*x 2+t*x 3=(1-T)*X 2+T*X 3; rw [←e,←f,←E,←F]; linear_combination (s+r)/2
        · change (1-t)*x 3+t*x 0=(1-T)*X 3+T*X 0; rw [←f,←F]; linear_combination (s-r)/2
      exact ⟨rows _ _ a,rows _ _ b⟩

end MathlibExt.Probability
