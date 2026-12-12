/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Precisely twice as many one-frequency sign tables exist as there are cube frequencies.**
The table with label $(b,S)$ is the parity on $S$ multiplied by the sign encoded by $b$.
These labels give distinct tables and exhaust the sign-valued functions having exactly one
nonzero Walsh coefficient. Consequently their number is $2\cdot2^n$, also when $n=0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.2, p. 35, asks for the number of sign-valued tables with
exactly one nonzero Fourier coefficient. The count and the bijective signed-parity
parametrization, including the zero-dimensional case, are proved here. -/
theorem single_frequency_sign_count (n : ℕ) :
    let tab := fun (k : Bool × Finset (Fin n)) (x : BoolCube n) => cubeVal k.1*cubeChi n k.2 x
    let good := fun f : BoolCube n → ℝ => (∀ x, f x=1 ∨ f x= -1) ∧ ∃! S,boolFourierCoeff n f S≠0
    Function.Injective tab ∧ (∀ f,good f ↔ ∃! k,tab k=f) ∧
      (Set.range tab).ncard=2*2^n := by
  classical
  intro tab good
  have cf k S : boolFourierCoeff n (tab k) S=if k.2=S then cubeVal k.1 else 0 := by
    dsimp only [tab]; rw [boolFourierCoeff_const_mul,boolFourierCoeff_cubeChi]; split_ifs <;> simp
  have inj : Function.Injective tab := by
    rintro ⟨b,S⟩ ⟨c,T⟩ eq; have v := congrArg (fun f => boolFourierCoeff n f S) eq
    simp only [cf,ite_true] at v; by_cases e : T=S
    · subst T; simp only [ite_true] at v; cases b <;> cases c <;> first | rfl | norm_num at v
    · simp [e] at v
  have sign (k : Bool × Finset (Fin n)) : good (tab k) := by
    refine ⟨fun x => ?_,k.2,by simp [cf],?_⟩
    · rcases cubeChi_eq_one_or_neg_one k.2 x with h|h <;> cases e : k.1 <;> simp [tab,h,e]
    · intro T h; by_contra ne; simp [cf,Ne.symm ne] at h
  refine ⟨inj,?_,?_⟩
  · intro f; constructor
    · rintro ⟨hf,S,nz,un⟩; let c := boolFourierCoeff n f S
      have reprF x : f x=c*cubeChi n S x := by
        rw [←sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single S];
        · intro T _ ne; have zero : boolFourierCoeff n f T=0 := by by_contra z; exact ne (un T z)
          rw [zero,zero_mul]
        · simp
      have at0 := hf (fun _ => true); rw [reprF] at at0
      simp only [cubeChi,cubeVal_true,prod_const_one,mul_one] at at0
      rcases at0 with h|h
      · have eq : tab (true,S)=f := funext (fun x => by rw [reprF,h]; rfl)
        exact ⟨_,eq,fun k e => inj (e.trans eq.symm)⟩
      · have eq : tab (false,S)=f := funext (fun x => by rw [reprF,h]; rfl)
        exact ⟨_,eq,fun k e => inj (e.trans eq.symm)⟩
    · rintro ⟨k,rfl,_⟩; exact sign k
  · rw [Set.ncard_range_of_injective inj]; simp

end BooleanCube
