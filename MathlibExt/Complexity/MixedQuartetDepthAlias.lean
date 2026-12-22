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

/-- **Mixed quartet splits have a two-depth alias only at balanced split weights.**
A fresh quartet split is drawn with positive probabilities. At internal depth $n$ the
square root of each complementary-pair product is a common positive pendant factor
times $w_i+(1-w_i)t^n$, with $0<t<1$. Two depths identify this factor, the gain and
all split weights unless the three weights are equal. For equal weights the competing
gain may instead be $(1-t)/(1+2t)$; a third depth distinguishes distinct partners.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.2, p. 23, encodes parity as a product of coordinate signs.
The repeated-edge identification for mixed quartet splits is proved here. -/
theorem mixed_quartet_depth_alias (t s g G : ℝ) (w v : Fin 3 → ℝ) (pt : t ∈ Ioo (0 : ℝ) 1)
    (ps : s ∈ Ioo (0 : ℝ) 1) (pg : 0 < g) (pG : 0 < G)
    (weights : (∀ i, 0 < w i) ∧ ∑ i, w i = 1) (other : (∀ i, 0 < v i) ∧ ∑ i, v i = 1) :
    let R := fun (t g : ℝ) (w : Fin 3 → ℝ) (n : ℕ) i => g*(t^n+(1-t^n)*w i)
    let same := R t g w 1=R s G v 1 ∧ R t g w 2=R s G v 2
    same ↔ (t=s ∧ g=G ∧ w=v) ∨
      ((∀ i,w i=1/3 ∧ v i=1/3) ∧ s=(1-t)/(1+2*t) ∧ g*(1+2*t)=G*(1+2*s) ∧
        (R t g w 3 0=R s G v 3 0 ↔ t=s)) := by
  intro R same; have total := weights.2; have alt := other.2
  have fd z (h : z∈Ioo (0:ℝ) 1) : 0<1+2*z := by linarith only [h.1]
  have sums (h : ℝ) (q : Fin 3 → ℝ) (norm : ∑ i,q i=1) (z : ℝ) (n : ℕ) :
      (∑ i,R z h q n i)=h*(1+2*z^n) := by
    rw [Fin.sum_univ_three] at norm ⊢; dsimp only [R]; linear_combination h*(1-z^n)*norm
  have diff (z h : ℝ) (q : Fin 3 → ℝ) i j : R z h q 2 i-R z h q 2 j=
      (1+z)*(R z h q 1 i-R z h q 1 j) := by dsimp only [R]; ring
  constructor
  · rintro ⟨u,b⟩; have x := congrArg (fun f : Fin 3 → ℝ => ∑ i,f i) u
    have y := congrArg (fun f : Fin 3 → ℝ => ∑ i,f i) b
    change (∑ i,R t g w 1 i)=∑ i,R s G v 1 i at x
    change (∑ i,R t g w 2 i)=∑ i,R s G v 2 i at y
    rw [sums _ _ total,sums _ _ alt,pow_one,pow_one] at x; rw [sums _ _ total,sums _ _ alt] at y
    by_cases e : t=s
    · left; subst s; have gg := mul_right_cancel₀ (fd t pt).ne' x; subst G
      refine ⟨rfl,rfl,?_⟩; funext i; have h := mul_left_cancel₀ pg.ne' (congrFun u i)
      exact mul_left_cancel₀ (sub_pos.mpr pt.2).ne' (by simpa only [pow_one,add_right_inj] using h)
    · right; have flat i j : R t g w 1 i=R t g w 1 j := by
        have m := diff t g w i j; rw [b,u,diff s G v] at m
        have z : (s-t)*(R s G v 1 i-R s G v 1 j)=0 := by linear_combination m
        rw [u]; exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (Ne.symm e)))
      have eqs (q : Fin 3 → ℝ) (z h : ℝ) (hz : z<1) (ph : 0<h) (norm : ∑ i,q i=1)
          (f : ∀ i j,R z h q 1 i=R z h q 1 j) : ∀ i,q i=1/3 := by
        have c i j : q i=q j := by
          have b := mul_left_cancel₀ ph.ne' (f i j)
          apply mul_left_cancel₀ (sub_pos.mpr hz).ne'
          simpa only [pow_one,add_right_inj] using b
        intro i; rw [Fin.sum_univ_three,c 0 i,c 1 i,c 2 i] at norm; linarith only [norm]
      have fw := eqs w t g pt.2 pg total flat; have fv := eqs v s G ps.2 pG alt (u ▸ flat)
      have id : g*(t-s)*(t+s+2*t*s-1)=0 := by linear_combination ((1+2*s)*y-(1+2*s^2)*x)/2
      have rel := (mul_eq_zero.mp id).resolve_left (mul_ne_zero pg.ne' (sub_ne_zero.mpr e))
      refine ⟨fun i => ⟨fw i,fv i⟩,(eq_div_iff (fd t pt).ne').mpr (by linarith only [rel]),x,?_⟩
      constructor
      · intro h; dsimp only [R] at h; rw [fw,fv] at h
        have id3 : g*(t-s)*(t^2+t*s+s^2+2*t*s*(t+s)-1)=0 := by
          linear_combination (3*(1+2*s)*h-(1+2*s^3)*x)/2
        have f := (mul_eq_zero.mp id3).resolve_left (mul_ne_zero pg.ne' (sub_ne_zero.mpr e))
        have bad : 3*t*s=0 := by linear_combination (t+s+1)*rel-f
        exact ((mul_pos (mul_pos (by norm_num) pt.1) ps.1).ne' bad).elim
      · exact fun z => (e z).elim
  · rintro (⟨rfl,rfl,rfl⟩|⟨both,partner,scale,_⟩)
    · exact ⟨rfl,rfl⟩
    · have rel := (eq_div_iff (fd t pt).ne').mp partner; constructor <;> funext i <;>
        dsimp only [R] <;> rw [(both i).1,(both i).2]
      · linear_combination scale/3
      · apply mul_right_cancel₀ (fd s ps).ne'; linear_combination
          ((1+2*s^2)*scale+2*g*(t-s)*rel)/3

end MathlibExt.Probability
