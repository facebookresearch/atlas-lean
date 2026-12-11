/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.Analysis.Fourier.BooleanCubeFKN

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def pad {n} : Bool × BoolCube n ≃ BoolCube (n + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _)).trans <|
    (show Bool × BoolCube n ≃ Bool × BoolCube n from
      ⟨fun (b,x) => (b,fun i => b == x i),fun (b,x) => (b,fun i => b == x i),
       by
         rintro ⟨b,x⟩; apply congrArg (fun y : BoolCube n => (b,y))
         funext i; change (b == (b == x i)) = x i; cases b <;> cases x i <;> rfl,
       by
         rintro ⟨b,x⟩; apply congrArg (fun y : BoolCube n => (b,y))
         funext i; change (b == (b == x i)) = x i; cases b <;> cases x i <;> rfl⟩).trans
      (Fin.consEquiv (fun _ => Bool))
private lemma avg_pad {n} (g : BoolCube (n + 1) → ℝ) : (𝔼 y,g y) = 𝔼 b,𝔼 x,g (pad (b,x)) := by
  rw [← Fintype.expect_equiv pad (fun p => g (pad p)) g (fun _ => rfl),
    ← univ_product_univ,expect_product]

open Classical in
/-- **First-two-level concentration gives a Boolean one-junta.**
There is a universal positive constant $C$ such that for any sign-valued table on the
uniform $n$-bit cube, including $n=0$, the following holds. If the squared coefficients on
the empty frequency and all singletons have sum at least $1-\delta$, for $\delta\ge0$,
the table disagrees on at most a $C\delta$ fraction with one constant sign or one signed
coordinate. No balance condition is imposed, and the approximating function need not use
a coordinate at all.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The FKN theorem, p. 61, assumes concentration on the singleton level.
Exercise 2.49, p. 65, asks for the one-junta conclusion when the empty coefficient is also
retained. The stated universal-constant version including zero input bits is proved here. -/
theorem one_junta_from_low_levels : ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (f : BoolCube n → ℝ),
    (∀ x, f x=1 ∨ f x= -1) → ∀ δ : ℝ, 0 ≤ δ →
    1-δ ≤ boolFourierCoeff n f ∅ ^2 + ∑ i : Fin n,boolFourierCoeff n f {i} ^2 →
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ (boolDist f (fun _ => s) ≤ C*δ ∨
      ∃ i : Fin n, boolDist f (fun x => s*cubeVal (x i)) ≤ C*δ) := by
  classical
  obtain ⟨K,hK⟩ := fkn_theorem; refine ⟨1+|K|,by positivity,?_⟩
  intro n f sign δ nonneg low
  let H (y : BoolCube (n + 1)) := cubeVal (pad.symm y).1*f (pad.symm y).2
  have val b x : H (pad (b,x))=cubeVal b*f x := by simp [H]
  have sg y : H y=1 ∨ H y= -1 := by
    obtain ⟨⟨b,x⟩,rfl⟩ := pad.surjective y; rw [val]
    cases b <;> rcases sign x with h|h <;> simp [h]
  have ch0 b (x : BoolCube n) : cubeVal (pad (b,x) 0) = cubeVal b := by
    simp [pad,Fin.consEquiv_apply]
  have ch i b (x : BoolCube n) : cubeVal (pad (b,x) i.succ) = cubeVal b*cubeVal (x i) := by
    simp [pad,Fin.consEquiv_apply]
  have leftCancel (b : Bool) (t : ℝ) : cubeVal b*t*cubeVal b=t := by cases b <;> simp
  have cancel (b : Bool) (t u : ℝ) : (cubeVal b*t)*(cubeVal b*u)=t*u := by cases b <;> simp
  have co0 : boolFourierCoeff (n + 1) H {0} = boolFourierCoeff n f ∅ := by
    rw [boolFourierCoeff_eq_expect,avg_pad,boolFourierCoeff_eq_expect]
    simp only [val,cubeChi_singleton,ch0,leftCancel,Fintype.expect_const,cubeChi_empty,mul_one]
  have co i : boolFourierCoeff (n + 1) H {i.succ} = boolFourierCoeff n f {i} := by
    rw [boolFourierCoeff_eq_expect,avg_pad,boolFourierCoeff_eq_expect]
    simp only [cubeChi_singleton,val,ch,cancel,Fintype.expect_const]
  have level : (∑ S : Finset (Fin (n + 1)) with S.card=1,boolFourierCoeff (n + 1) H S^2) =
      boolFourierCoeff n f ∅^2 + ∑ i : Fin n,boolFourierCoeff n f {i}^2 := by
    rw [show univ.filter (fun S : Finset (Fin (n + 1)) => S.card=1) = univ.image singleton by
      ext S; simp only [mem_filter,mem_univ,true_and,card_eq_one,mem_image]; constructor
      · rintro ⟨i,rfl⟩; exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩; exact ⟨i,rfl⟩]
    rw [sum_image (fun _ _ _ _ hh => singleton_injective hh),Fin.sum_univ_succ,co0]; simp_rw [co]
  obtain ⟨j,hj⟩ := hK _ (by omega) H sg δ (level ▸ low)
  obtain ⟨s,hs,dist⟩ : ∃ s : ℝ, (s=1 ∨ s= -1) ∧
      boolDist H (fun y => s*cubeVal (y j)) ≤ (1+|K|)*δ := by
    have big : K*δ ≤ (1+|K|)*δ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) nonneg
    rcases hj with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h.trans big⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h.trans big⟩
  refine ⟨s,hs,?_⟩; unfold boolDist at dist; rw [avg_pad] at dist
  refine Fin.cases ?_ (fun i => ?_) j dist
  · intro h; left; simpa [boolDist,val,ch0,mul_comm s,ne_eq] using h
  · intro h; right; refine ⟨i,?_⟩
    simpa [boolDist,val,ch,mul_left_comm s,ne_eq] using h

end BooleanCube
