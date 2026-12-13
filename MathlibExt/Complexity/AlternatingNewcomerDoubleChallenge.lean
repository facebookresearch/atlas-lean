/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem rosterRoots (a b c A B C : ℝ) (ab : a < b) (bc : b < c) (AB : A < B)
    (BC : B < C) (s : a + b + c = A + B + C)
    (p : a * b + b * c + a * c = A * B + B * C + A * C)
    (r : a * b * c = A * B * C) : a=A ∧ b=B ∧ c=C := by
  have poly z : (z-a)*(z-b)*(z-c)=(z-A)*(z-B)*(z-C) := by
    linear_combination -z^2*s+z*p-r
  have lower (x y z t : ℝ) (lt : t<x) (xy : x<y) (yz : y<z) : (t-x)*(t-y)*(t-z)≠0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr lt.ne) (sub_ne_zero.mpr (lt.trans xy).ne))
      (sub_ne_zero.mpr ((lt.trans xy).trans yz).ne)
  have aa : a=A := by
    rcases lt_trichotomy a A with l|e|l
    · have eq := poly a; rw [sub_self,zero_mul,zero_mul] at eq
      exact ((lower _ _ _ _ l AB BC) eq.symm).elim
    · exact e
    · have eq := poly A; rw [sub_self,zero_mul,zero_mul] at eq
      exact ((lower _ _ _ _ l ab bc) eq).elim
  rw [←aa] at s p; have bb : b=B := by
    have z : (b-B)*(b-C)=0 := by linear_combination (a+b)*s-p
    rcases mul_eq_zero.mp z with h|h
    · exact sub_eq_zero.mp h
    · exfalso; linarith only [h,s,bc,BC]
  exact ⟨aa,bb,by linarith only [s,bb]⟩

/-- **One repeated challenger source resolves a balanced alternating newcomer scan.**
Mark one of three names from an unknown positive probability law. Draw challengers
independently until a name differs from the mark. Two positive normalized challenger laws
alternate, with either one allowed to start. Assume their three coordinate products are
equal, and orient the names by strictly increasing mass under the first challenger law.
Observe the common two-draw survival and the two one-draw survival probabilities. Add just
the survival probability for two draws *both* from the first challenger. These four numbers
identify both challenger laws and the mark probabilities in that orientation. Without the
extra reading, even all alternating survival lengths need not identify the challenger laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The alternating-source newcomer identification is derived here. -/
theorem alternating_newcomer_double_challenge (x y w X Y W : Fin 3 → ℝ)
    (px : ∀ i, 0 < x i ∧ 0 < X i) (py : ∀ i, 0 < y i ∧ 0 < Y i)
    (pw : ∀ i, 0 < w i ∧ 0 < W i) (ord : StrictMono x) (Ord : StrictMono X)
    (norm : (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 ∧ (∑ i, w i) = 1)
    (Norm : (∑ i, X i) = 1 ∧ (∑ i, Y i) = 1 ∧ (∑ i, W i) = 1)
    (t : ℝ) (joint : ∀ i, x i * y i = t ∧ X i * Y i = t) :
    let mark := fun (w f : Fin 3 → ℝ) => ∑ i,w i*f i
    (mark w x=mark W X ∧ mark w y=mark W Y ∧
      mark w (fun i => (x i)^2)=mark W (fun i => (X i)^2)) ↔
      x=X ∧ y=Y ∧ w=W := by
  intro mark
  have three (f : Fin 3 → ℝ) : (∑ i,f i)=f 0+(f 1+f 2) := by simp [Fin.sum_univ_succ]
  constructor
  · rintro ⟨first,second,square⟩
    have symm (a b v : Fin 3 → ℝ) (n : (∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧ (∑ i,v i)=1)
        (e : ∀ i,a i*b i=t) :
        let k := a 0*a 1+a 1*a 2+a 0*a 2
        a 0*a 1*a 2=t*k ∧ k*(1-mark v b)=mark v a-mark v (fun i => (a i)^2) := by
      intro k; obtain ⟨na,nb,nv⟩ := n; rw [three] at na nb nv
      have prod : a 0*a 1*a 2=t*k := by
        dsimp only [k]; linear_combination -a 0*a 1*a 2*nb+a 1*a 2*e 0+a 0*a 2*e 1+a 0*a 1*e 2
      refine ⟨prod,?_⟩
      have root (i : Fin 3) : k*(1-b i)=a i-(a i)^2 := by
        have rr : (a i-a 0)*(a i-a 1)*(a i-a 2)=0 := by fin_cases i <;> simp
        have h : a i*(k*(1-b i)-(a i-(a i)^2))=0 := by
          dsimp only [k] at *; linear_combination rr+(a i)^2*na+prod-
            (a 0*a 1+a 1*a 2+a 0*a 2)*e i
        rcases mul_eq_zero.mp h with z|z
        · have tt := e i; rw [z,zero_mul] at tt
          have tt0 := (joint 0).1; nlinarith only [tt,tt0,mul_pos (px 0).1 (py 0).1]
        · exact sub_eq_zero.mp z
      have agg := sum_congr (s₁:=univ) rfl fun i _ => congrArg (v i*·) (root i)
      dsimp only [mark]; simp only [three] at agg ⊢; linear_combination agg-k*nv
    have a := symm x y w norm (fun i => (joint i).1)
    have b := symm X Y W Norm (fun i => (joint i).2)
    have under : mark W Y<1 := by
      have yy (i : Fin 3) : Y i<1 := by
        have h := Norm.2.1; rw [three] at h; fin_cases i
        · change Y 0<1; linarith only [h,(py 1).2,(py 2).2]
        · change Y 1<1; linarith only [h,(py 0).2,(py 2).2]
        · change Y 2<1; linarith only [h,(py 0).2,(py 1).2]
      calc
        _ < ∑ i,W i*1 := sum_lt_sum_of_nonempty (univ_nonempty) (fun i _ =>
          mul_lt_mul_of_pos_left (yy i) (pw i).2)
        _ = 1 := by simpa using Norm.2.2
    have pr := a.2; rw [first,second,square,←b.2] at pr
    have eq := mul_right_cancel₀ (sub_pos.mpr under).ne' pr
    have total := norm.1.trans Norm.1.symm; simp only [three] at total
    have names := rosterRoots _ _ _ _ _ _ (ord (by decide : (0:Fin 3)<1))
      (ord (by decide : (1:Fin 3)<2)) (Ord (by decide : (0:Fin 3)<1))
      (Ord (by decide : (1:Fin 3)<2)) (by linarith only [total]) eq (by rw [a.1,b.1,eq])
    have ex : x=X := funext fun i => by
      fin_cases i <;> first | exact names.1 | exact names.2.1 | exact names.2.2
    subst X; have ey : y=Y := funext fun i =>
      mul_left_cancel₀ (px i).1.ne' ((joint i).1.trans (joint i).2.symm)
    refine ⟨rfl,ey,?_⟩
    have sw := norm.2.2.trans Norm.2.2.symm
    have isolate (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (all : ∀ l,l=i ∨ l=j ∨ l=k) : w i=W i := by
      let f := fun l => (w l-W l)*(x l-x j)*(x l-x k)
      have e : (∑ l,f l)=0 := by
        dsimp only [f,mark] at *; simp only [Fin.sum_univ_succ] at *
        linear_combination square-(x j+x k)*first+x j*x k*sw
      rw [sum_eq_single i] at e
      · exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
          (sub_ne_zero.mpr (fun h => ik (ord.injective h))))).resolve_right
          (sub_ne_zero.mpr (fun h => ij (ord.injective h))))
      · intro l _ li; rcases all l with eq|eq|eq
        · exact (li eq).elim
        · simp [f,eq]
        · simp [f,eq]
      · simp
    funext i; fin_cases i
    · exact isolate 0 1 2 (by decide) (by decide) (by decide)
    · exact isolate 1 0 2 (by decide) (by decide) (by decide)
    · exact isolate 2 1 0 (by decide) (by decide) (by decide)
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability
