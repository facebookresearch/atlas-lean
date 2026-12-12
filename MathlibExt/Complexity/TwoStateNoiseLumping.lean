/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A bit event gives a two-state cube noise chain exactly on one nonconstant level.**
Take a nonconstant zero-one table on a finite cube. At one retention strictly between
zero and one, the chance of landing in the event depends only on current membership
if and only if all its occupied nonempty Walsh frequencies have the same size $k$.
That size is unique and positive. At every retention $t\in[0,1]$ the next-event chance
from membership value $b$ is $\mu+t^k(b-\mu)$, where $\mu$ is the uniform event mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, specifies the independent-coordinate noise
channel. The one-level criterion for two-state lumping is proved here. -/
theorem two_state_noise_lumping {n : ℕ} (f : BoolCube n → ℝ) (binary : ∀ x, f x = 0 ∨ f x = 1)
    (nonconst : ∃ x y, f x ≠ f y) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := 𝔼 x,f x
    let level := fun k : ℕ => ∀ S : Finset (Fin n),S.Nonempty → boolFourierCoeff n f S≠0 → S.card=k
    ((∀ x y,f x=f y → boolNoiseOp r f x=boolNoiseOp r f y) ↔ ∃! k,0<k ∧ level k) ∧
      ∀ k,level k → ∀ t x,boolNoiseOp t f x=μ+t^k*(f x-μ) := by
  classical
  intro μ level
  have someFreq : ∃ S : Finset (Fin n),S.Nonempty ∧ boolFourierCoeff n f S≠0 := by
    by_contra! zero; obtain ⟨x,y,ne⟩ := nonconst; apply ne
    have constant z : f z=boolFourierCoeff n f ∅ := by
      rw [←sum_boolFourierCoeff_mul_cubeChi f z,sum_eq_single ∅]; · simp
      · intro i _ hi; rw [zero _ (nonempty_iff_ne_empty.mpr hi),zero_mul]
      · simp
    rw [constant,constant]
  have uniform k (lk : level k) t x : boolNoiseOp t f x=μ+t^k*(f x-μ) := by
    have split (s : ℝ) : boolNoiseOp s f x=μ+s^k*(f x-μ) := by
      rw [boolNoiseOp_eq_sum]; let F := (univ : Finset (Finset (Fin n))).erase ∅
      have e := sum_erase_add univ (fun S => boolFourierCoeff n f S*cubeChi n S x) (mem_univ ∅)
      rw [sum_boolFourierCoeff_mul_cubeChi,cubeChi_empty,mul_one,
        ←expect_eq_boolFourierCoeff_empty] at e
      rw [←sum_erase_add univ _ (mem_univ (∅ : Finset (Fin n)))]; simp only [card_empty,pow_zero,
        cubeChi_empty,one_mul,mul_one,←expect_eq_boolFourierCoeff_empty]
      have c S (hs : S∈F) : s^S.card*boolFourierCoeff n f S*cubeChi n S x=
          s^k*(boolFourierCoeff n f S*cubeChi n S x) := by
        by_cases z : boolFourierCoeff n f S=0
        · simp [z]
        · rw [lk S (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1) z]; ring
      rw [sum_congr rfl c,←mul_sum]; dsimp only [F,μ] at *; linarith only [congrArg (s^k*·) e]
    exact split t
  refine ⟨⟨?_,fun ⟨k,⟨pk,lk⟩,_⟩ x y eq => by rw [uniform _ lk,uniform _ lk,eq]⟩,uniform⟩
  intro lump
  obtain ⟨x,y,diff⟩ := nonconst
  have has : ∃ x y,f x=0 ∧ f y=1 := by
    rcases binary x with a|a <;> rcases binary y with b|b
    · exact (diff (a.trans b.symm)).elim
    · exact ⟨x,y,a,b⟩
    · exact ⟨y,x,b,a⟩
    · exact (diff (a.trans b.symm)).elim
  obtain ⟨u,v,zu,ov⟩ := has; let b := boolNoiseOp r f u; let a := boolNoiseOp r f v-b
  have affine : boolNoiseOp r f=fun z => (b+a*f z) := by
    funext z; rcases binary z with e|e
    · rw [e,mul_zero,add_zero]; exact lump z u (e.trans zu.symm)
    · rw [e,mul_one]; have eq := lump z v (e.trans ov.symm); dsimp only [a]; linarith only [eq]
  have freq S (hs : S.Nonempty) (fS : boolFourierCoeff n f S≠0) : r^S.card=a := by
    have eq := boolFourierCoeff_boolNoiseOp r f S
    rw [affine,boolFourierCoeff_add,boolFourierCoeff_const,boolFourierCoeff_const_mul,
      ite_eq_right hs.ne_empty,zero_add] at eq; exact mul_right_cancel₀ fS eq.symm
  obtain ⟨S,hs,nz⟩ := someFreq; refine ⟨S.card,⟨card_pos.mpr hs,?_⟩,?_⟩
  · intro T t nt
    have ord : StrictAnti (fun k : ℕ => r^k) := fun _ _ h => pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 h
    exact ord.injective ((freq T t nt).trans (freq S hs nz).symm)
  · intro k h; exact (h.2 S hs nz).symm

end BooleanCube
