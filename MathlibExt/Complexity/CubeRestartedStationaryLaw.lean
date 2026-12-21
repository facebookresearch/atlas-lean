/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Restarting a cube walk determines a unique stationary density and all coefficient errors.**
On the finite fair cube let $p$ be the density of the translation step and $b$ the restart
density. At each step restart with probability $0<a\le1$. For every real score $g$, use
$Tg=ab+(1-a)(p*g)$, with uniform-cube convolution. The stationary density $h$ is the only fixed
point among all real scores: $Tg=g$ if and only if $g=h$. Writing $c_S=\widehat p(S)$,
the stationary coefficient at $S$ is $a\widehat b(S)/(1-(1-a)c_S)$. From any initial
score the error at this label after $t$ updates is the initial error times $((1-a)c_S)^t$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, diagonalizes convolution in the parity basis. The
unique probability density of a walk with a positive restart probability and arbitrary restart
and step laws, including the exact transient coefficient errors, is proved here. -/
theorem cube_restarted_stationary_law {n : ℕ} (p b : BoolCube n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (mp : (𝔼 x, p x) = 1) (hb : ∀ x, 0 ≤ b x) (mb : (𝔼 x, b x) = 1)
    (a : ℝ) (ha : 0 < a) (bound : a ≤ 1) :
    let T := fun (g : BoolCube n → ℝ) x => a*b x + (1-a)*boolConv p g x
    let d := fun S => (1-a)*boolFourierCoeff n p S
    ∃ h : BoolCube n → ℝ, (∀ x, 0 ≤ h x) ∧ (𝔼 x, h x) = 1 ∧ T h = h ∧
      (∀ g, T g = g ↔ g = h) ∧
      (∀ S, boolFourierCoeff n h S = a*boolFourierCoeff n b S/(1-d S)) ∧
      ∀ g t S, boolFourierCoeff n (T^[t] g) S - boolFourierCoeff n h S =
        d S^t*(boolFourierCoeff n g S-boolFourierCoeff n h S) := by
  classical
  intro T d
  let c := boolFourierCoeff n
  have cp S : c p S ≤ 1 := by
    dsimp only [c]; rw [←mp,boolFourierCoeff_eq_expect]; apply expect_le_expect; intro x _
    rcases cubeChi_eq_one_or_neg_one S x with pos|neg
    · simp [pos]
    · rw [neg,mul_neg_one]; linarith only [hp x]
  have pos S : 0 < 1-d S := by
    have le := mul_le_mul_of_nonneg_left (cp S) (sub_nonneg.mpr bound)
    dsimp only [c] at le; dsimp only [d]; linarith
  let Q := fun S => a*c b S/(1-d S)
  let h := fun x => ∑ S,Q S*cubeChi n S x
  have cf S : c h S=Q S := boolFourierCoeff_sum_mul_cubeChi Q S
  have step g S : c (T g) S=a*c b S+d S*c g S := by
    dsimp only [T,c,d]; rw [boolFourierCoeff_add,boolFourierCoeff_const_mul,
      boolFourierCoeff_const_mul,boolFourierCoeff_boolConv]; ring
  have fix : T h=h := by
    apply boolFourierCoeff_injective; funext S; rw [show boolFourierCoeff n (T h) S=_ from step h S]
    change a*c b S+d S*c h S=c h S; rw [cf]; dsimp only [Q]; field_simp [(pos S).ne']; ring
  have ce (f : BoolCube n → ℝ) : c f ∅=𝔼 x,f x := (expect_eq_boolFourierCoeff_empty f).symm
  have sumh : (𝔼 x,h x)=1 := by
    rw [←ce,cf]; dsimp only [Q,d]
    rw [ce,mb,show boolFourierCoeff n p ∅=1 from (ce p).trans mp]; ring_nf; exact div_self ha.ne'
  obtain ⟨z,_,minz⟩ := exists_min_image univ h univ_nonempty
  have atmin : h z ≤ boolConv p h z := by
    calc h z = 𝔼 y,p y*h z := by rw [←expect_mul,mp,one_mul]
         _ ≤ _ :=
           expect_le_expect (fun y _ => mul_le_mul_of_nonneg_left (minz _ (mem_univ _)) (hp y))
  have hpos : 0 ≤ h z := by
    have eq := congrFun fix z; change a*b z+(1-a)*boolConv p h z=h z at eq
    have le := mul_le_mul_of_nonneg_left atmin (sub_nonneg.mpr bound)
    by_contra! neg; nlinarith only [eq,le,mul_neg_of_pos_of_neg ha neg,mul_nonneg ha.le (hb z)]
  refine ⟨h,fun x => hpos.trans (minz x (mem_univ _)),sumh,fix,?_,cf,?_⟩
  · intro g; constructor
    · intro eq; apply boolFourierCoeff_injective; funext S
      have v := step g S; rw [eq] at v; change c g S=c h S; rw [cf]; dsimp only [Q]
      apply (eq_div_iff (pos S).ne').mpr; linarith only [v]
    · rintro rfl; exact fix
  · intro g t S; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',pow_succ]; change c (T _) S-c h S=_
      rw [step]; have v := step h S; rw [fix] at v
      change c (T^[t] g) S-c h S=_ at ih; linear_combination d S*ih-v

end BooleanCube
