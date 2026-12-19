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

private theorem unorderedRoots {a b c d : ℝ} (s : a + b = c + d) (p : a * b = c * d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have root : (a-c)*(a-d)=0 := by linear_combination a*s-p
  rcases mul_eq_zero.mp root with x|x
  · exact Or.inl ⟨sub_eq_zero.mp x,by linarith only [s,x]⟩
  · exact Or.inr ⟨sub_eq_zero.mp x,by linarith only [s,x]⟩

/-- **Success and failure run readings align the biases of four ordered bits.**
For four independent bits read the probabilities of an all-success run and of a run
of at least three successes. Read the two analogous failure probabilities and the
expected count of adjacent success pairs. If the two endpoints have unequal interior
biases and both middle biases are interior, the five reports determine the ordered
biases up to reversal. In particular the count histogram need not be known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, uses independent bits with unequal biases.
Reconstructing their ordered biases from run and adjacency reports is proved here. -/
theorem four_bit_run_order (a b c d A B C D : ℝ)
    (ok : ∀ t ∈ ({a, b, c, d, A, B, C, D} : Finset ℝ),
    t ∈ Ioo (0 : ℝ) 1) (ne : a ≠ d) :
    let H := fun a b c d : ℝ => (a*b*c*d,a*b*c+b*c*d-a*b*c*d,
      (1-a)*(1-b)*(1-c)*(1-d),(1-b)*(1-c)*((1-a)+(1-d)-(1-a)*(1-d)),a*b+b*c+c*d)
    H A B C D=H a b c d ↔ (A,B,C,D)=(a,b,c,d) ∨ (A,B,C,D)=(d,c,b,a) := by
  intro H
  have ha := ok a (by simp); have hb := ok b (by simp); have hc := ok c (by simp)
  have hd := ok d (by simp); have hA := ok A (by simp); have hB := ok B (by simp)
  have hC := ok C (by simp); have hD := ok D (by simp)
  let u := (a+d)/(a*d); let v := (2-a-d)/((1-a)*(1-d))
  have u0 : u*(a*d)=a+d := div_mul_cancel₀ _ (mul_pos ha.1 hd.1).ne'
  have v0 : v*((1-a)*(1-d))=2-a-d :=
    div_mul_cancel₀ _ (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hd.2)).ne'
  have up : 2<u := by
    apply (lt_div_iff₀ (mul_pos ha.1 hd.1)).mpr
    nlinarith only [mul_pos ha.1 (sub_pos.mpr hd.2),mul_pos hd.1 (sub_pos.mpr ha.2)]
  have vp : 2<v := by
    apply (lt_div_iff₀ (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hd.2))).mpr
    nlinarith only [mul_pos ha.1 (sub_pos.mpr hd.2),mul_pos hd.1 (sub_pos.mpr ha.2)]
  have nz : 0<u*v-u-v := by nlinarith only [mul_pos (sub_pos.mpr up) (sub_pos.mpr vp),up,vp]
  constructor
  · intro h
    obtain ⟨p,f,q,g,adj⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ by simpa only [H,Prod.mk.injEq] using h)
    have u1 : u*(A*D)=A+D := by
      apply mul_left_cancel₀ (mul_pos hB.1 hC.1).ne'; linear_combination (u-1)*p-f+b*c*u0
    have v1 : v*((1-A)*(1-D))=2-A-D := by
      apply mul_left_cancel₀ (mul_pos (sub_pos.mpr hB.2) (sub_pos.mpr hC.2)).ne'
      linear_combination (v-1)*q-g+(1-b)*(1-c)*v0
    have ep : A*D=a*d := by
      apply mul_left_cancel₀ nz.ne'; linear_combination (v-1)*(u1-u0)-(v1-v0)
    have es : A+D=a+d := by rw [ep] at u1; linarith only [u1,u0]
    have mp : B*C=b*c := by
      apply mul_left_cancel₀ (mul_pos ha.1 hd.1).ne'; linear_combination p-B*C*ep
    have comp : (1-A)*(1-D)=(1-a)*(1-d) := by linear_combination ep-es
    have ms : B+C=b+c := by
      apply mul_left_cancel₀ (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hd.2)).ne'
      linear_combination -q+(1-B)*(1-C)*comp+(1-a)*(1-d)*mp
    rcases unorderedRoots es ep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases unorderedRoots ms mp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · have t : (A-D)*(B-C)=0 := by linear_combination adj
      have h := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne)); subst C
      exact Or.inl rfl
    · have t : (A-D)*(B-C)=0 := by linear_combination adj
      have h := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ne.symm)); subst C
      exact Or.inr rfl
    · exact Or.inr rfl
  · rintro (l|l) <;> simp only [Prod.mk.injEq] at l <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := l
    · rfl
    · dsimp only [H]; simp only [Prod.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end MathlibExt.Probability
