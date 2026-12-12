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

/-- **Two commuting mask blurs can be calibrated without an exclusive contrast for each.**
Mix a real table with its image under each of two known commuting involutions, in two
separate observations. A mask with attenuation $r$ keeps the original with probability
$(1+r)/2$. Suppose the first attenuation is nonzero. One nonzero contrast odd only
under the first mask and one odd under both suffice to identify the table and both
attenuations. No contrast odd only under the second mask is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.35, p. 63, studies a noise operator acting on one coordinate
at a time. The inverse using two separately blurred score tables is proved here. -/
theorem commuting_mask_calibration {I : Type*} (S T : I → I) (s2 : ∀ i, S (S i) = i)
    (t2 : ∀ i, T (T i) = i) (comm : ∀ i, T (S i) = S (T i)) (f g : I → ℝ)
    (a b c d : ℝ) (non : a ≠ 0) (i j : I) :
    let M := fun (K : I → I) (a : ℝ) (f : I → ℝ) k => ((1+a)*f k+(1-a)*f (K k))/2
    let E := fun (f : I → ℝ) k => f k-f (S k)+f (T k)-f (S (T k))
    let J := fun (f : I → ℝ) k => f k-f (S k)-f (T k)+f (S (T k))
    E f i≠0 → J f j≠0 → ((M S a f=M S c g ∧ M T b f=M T d g) ↔ a=c ∧ b=d ∧ f=g) := by
  intro M E J ei jj
  have left (f : I → ℝ) r k : E (M S r f) k=r*E f k := by dsimp only [M,E]; rw [s2,s2]; ring
  have right (f : I → ℝ) r k : E (M T r f) k=E f k := by
    dsimp only [M,E]; simp only [comm,t2]; ring
  have joint (f : I → ℝ) r k : J (M T r f) k=r*J f k := by
    dsimp only [M,J]; simp only [comm,t2]; ring
  constructor
  · rintro ⟨u,v⟩
    have preserved : E f i=E g i := by rw [←right f b i,v,right]
    have rate : a=c := by
      apply mul_right_cancel₀ ei; calc
        a*E f i = E (M S a f) i := (left f a i).symm
        _ = c*E f i := by rw [u,left,preserved]
    subst c
    have eq : f=g := funext fun k => by
      have x := congrFun u k; have y := congrFun u (S k)
      dsimp only [M] at x y; rw [s2] at y
      apply mul_left_cancel₀ non; linear_combination ((1+a)*x-(1-a)*y)/2
    subst g; refine ⟨rfl,?_,rfl⟩; apply mul_right_cancel₀ jj
    rw [←joint f b j,v,joint]
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
