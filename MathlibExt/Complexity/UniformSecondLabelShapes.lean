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

/-- **Three weighted labels have a uniform second pick at just two unordered shapes.**
Give three labels positive masses summing to one. Draw one label using its original mass. Remove it,
renormalize the other two and draw again. Each label can be equally likely to come second even when
the original law is
not uniform. Up to rearrangement, the sole such nonuniform law has a half and two
quarters. This concerns the second pick alone, not the joint ordered-pair law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, starts with a positive law on a finite alphabet.
The classification of size-biased samples with a uniform second label is proved here. -/
theorem uniform_second_label_shapes (a b c : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (s : a + b + c = 1) :
    let R := fun x y z : ℝ => y*x/(1-y)+z*x/(1-z)
    (R a b c=1/3 ∧ R b c a=1/3 ∧ R c a b=1/3) ↔
      (a=1/3 ∧ b=1/3 ∧ c=1/3) ∨ (a=1/2 ∧ b=1/4 ∧ c=1/4) ∨
        (a=1/4 ∧ b=1/2 ∧ c=1/4) ∨ (a=1/4 ∧ b=1/4 ∧ c=1/2) := by
  intro R
  let K := 1+a/(1-a)+b/(1-b)+c/(1-c)
  have da : 1-a≠0 := by linarith only [s,pb,pc]
  have db : 1-b≠0 := by linarith only [s,pa,pc]
  have dc : 1-c≠0 := by linarith only [s,pa,pb]
  have un x y z (hx : 1-x≠0) : R x y z=x*(1+x/(1-x)+y/(1-y)+z/(1-z))-x/(1-x) := by
    dsimp only [R]; field_simp [hx]; ring
  have cancel x y (hx : 1-x≠0) (hy : 1-y≠0) (eq : x*K-x/(1-x)=y*K-y/(1-y)) :
      x=y ∨ K*(1-x)*(1-y)=1 := by
    have h := (div_mul_cancel₀ x hx); have k := div_mul_cancel₀ y hy
    have p : (x-y)*(K*(1-x)*(1-y)-1)=0 := by
      linear_combination (1-x)*(1-y)*eq+(1-y)*h-(1-x)*k
    rcases mul_eq_zero.mp p with l|l <;>
      first | exact Or.inl (sub_eq_zero.mp l) | exact Or.inr (sub_eq_zero.mp l)
  have classify (r : R a b c=R b c a) (t : R b c a=R c a b) : a=b ∨ b=c ∨ c=a := by
    rw [un _ _ _ da,un _ _ _ db,show 1+b/(1-b)+c/(1-c)+a/(1-a)=K by dsimp [K]; ring] at r
    rw [un _ _ _ db,un _ _ _ dc,show 1+b/(1-b)+c/(1-c)+a/(1-a)=K by dsimp [K]; ring,
      show 1+c/(1-c)+a/(1-a)+b/(1-b)=K by dsimp [K]; ring] at t
    rcases cancel a b da db r with h|h; · exact Or.inl h
    rcases cancel b c db dc t with k|k; · exact Or.inr (Or.inl k)
    have nz : K*(1-b)≠0 := by
      intro z; rw [mul_assoc,mul_comm (1-a),←mul_assoc,z,zero_mul] at h; norm_num at h
    have z : (1-c)=(1-a) := by apply mul_left_cancel₀ nz; linear_combination k-h
    exact Or.inr (Or.inr (by linarith only [z]))
  constructor
  · rintro ⟨u,v,w⟩
    have double (x y : ℝ) (px : 0<x) (py : 0<y) (sum : x+y+y=1) (r : R x y y=1/3) :
        (x=1/3 ∧ y=1/3) ∨ (x=1/2 ∧ y=1/4) := by
      dsimp only [R] at r
      have h : 0<1-y := by linarith only [px,py,sum]
      field_simp [h.ne'] at r
      have eq : (3*y-1)*(4*y-1)=0 := by linear_combination -r+6*y*sum
      rcases mul_eq_zero.mp eq with f|f <;>
        first | left; constructor <;> linarith | right; constructor <;> linarith
    rcases classify (u.trans v.symm) (v.trans w.symm) with l|l|l
    · subst b; rcases double c a pc pa (by linarith only [s]) w with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inl ⟨f,f,e⟩
      · exact Or.inr (Or.inr (Or.inr ⟨f,f,e⟩))
    · subst c; rcases double a b pa pb s u with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inl ⟨e,f,f⟩
      · exact Or.inr (Or.inl ⟨e,f,f⟩)
    · subst c; rcases double b a pb pa (by linarith only [s]) v with ⟨e,f⟩|⟨e,f⟩
      · exact Or.inl ⟨f,e,f⟩
      · exact Or.inr (Or.inr (Or.inl ⟨f,e,f⟩))
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num [R]

end MathlibExt.Probability
