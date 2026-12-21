/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Exact joint move bills for finite ticket sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models a flat source by uniform finite sampling. The capped
two-ring relocation and the fixed-bill profile count are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CoupledRingTicketMoveBills
open Finset

/-- **Admissibility of a joint ticket flow with the same net receipts as a reference.**
On disjoint three- and five-edge directed rings, $a,b$ are signed reference edge
flows encoding the target net receipts. New edge counts must be integral, nonnegative
and within their separate capacities. The joint bill $K$ is total moves *above* the
reference total; a signed reference need not itself be admissible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan treats finite equiprobable sources. The paired directed
rings with priced one-step ticket moves are defined here. -/
def fits (a cap x : Fin 3 → ℤ) (b lim y : Fin 5 → ℤ) (K : ℤ) :=
  (∀ i,0≤x i ∧ x i≤cap i ∧ x (i+1)-x i=a (i+1)-a i) ∧
  (∀ j,0≤y j ∧ y j≤lim j ∧ y (j+1)-y j=b (j+1)-b j) ∧
  (∑ i,(x i-a i))+(∑ j,(y j-b j))=K

/-- **An integer interval indexes exactly the paired flows at a prescribed bill.**
Reference counts, edge capacities and cost difference are given. Compute the lowest
and highest feasible index by rounded edge bounds. Raising the index once shifts all
three short-ring flows by five and all five long-ring flows by minus three. There is
one joint flow per index and none outside the interval, so the exact count is the
nonnegative part of its inclusive length. The intervals apply also at negative bills.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan studies uniform finite sources. The coupled capacity bounds,
residue spacing and move-profile count on unequal rings are derived here. -/
theorem classify (a cap : Fin 3 → ℤ) (b lim : Fin 5 → ℤ) (K : ℤ) :
    let L := max (univ.sup' univ_nonempty (fun i ↦ (-a i-2*K+4)/5))
      (univ.sup' univ_nonempty (fun j ↦ (b j-K-lim j+2)/3))
    let H := min (univ.inf' univ_nonempty (fun i ↦ (cap i-a i-2*K)/5))
      (univ.inf' univ_nonempty (fun j ↦ (b j-K)/3))
    let X := fun t i ↦ a i+2*K+5*t; let Y := fun t j ↦ b j-K-3*t
    (∀ x y,fits a cap x b lim y K ↔ ∃! t,t∈Icc L H ∧ x=X t ∧ y=Y t) ∧
      ((Icc L H).image (fun t ↦ (X t,Y t))).card=(H+1-L).toNat := by
  classical
  intro L H X Y
  have box t : t∈Icc L H ↔ (∀ i,0≤X t i ∧ X t i≤cap i) ∧ (∀ j,0≤Y t j ∧ Y t j≤lim j) := by
    simp only [mem_Icc,L,H,max_le_iff,le_min_iff,sup'_le_iff,le_inf'_iff,mem_univ,true_implies]
    dsimp only [X,Y]; constructor
    · rintro ⟨⟨p,q⟩,r,s⟩; exact ⟨fun i ↦ by specialize p i; specialize r i; omega,
        fun j ↦ by specialize q j; specialize s j; omega⟩
    · rintro ⟨p,q⟩; exact ⟨⟨fun i ↦ by specialize p i; omega,fun j ↦ by specialize q j; omega⟩,
        fun i ↦ by specialize p i; omega,fun j ↦ by specialize q j; omega⟩
  have unique {t u} (h : X t=X u) : t=u := by have e := congrFun h 0; dsimp [X] at e; omega
  constructor
  · intro x y; constructor
    · rintro ⟨p,q,cost⟩
      let s := x 0-a 0; let r := y 0-b 0
      have same i : x i-a i=s := by
        have u := (p 0).2.2; have v := (p 1).2.2
        fin_cases i <;> norm_num [s] at * <;> omega
      have other j : y j-b j=r := by
        have u := (q 0).2.2; have v := (q 1).2.2; have m := (q 2).2.2; have n := (q 3).2.2
        fin_cases j <;> norm_num [r] at * <;> omega
      simp only [same,other,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at cost
      let t := (s-2*K)/5
      have xeq : x=X t := by funext i; have h := same i; dsimp only [t,X]; omega
      have yeq : y=Y t := by funext j; have h := other j; dsimp only [t,Y]; omega
      refine ⟨t,⟨(box t).mpr ?_,xeq,yeq⟩,fun u h ↦ unique (h.2.1.symm.trans xeq)⟩
      rw [←xeq,←yeq]; exact ⟨fun i ↦ ⟨(p i).1,(p i).2.1⟩,fun j ↦ ⟨(q j).1,(q j).2.1⟩⟩
    · rintro ⟨t,⟨ok,rfl,rfl⟩,_⟩; obtain ⟨p,q⟩ := (box t).mp ok
      refine ⟨fun i ↦ ⟨(p i).1,(p i).2,by dsimp [X]; ring⟩,
        fun j ↦ ⟨(q j).1,(q j).2,by dsimp [Y]; ring⟩,?_⟩
      have f i : X t i-a i=2*K+5*t := by dsimp [X]; ring
      have g j : Y t j-b j= -K-3*t := by dsimp [Y]; ring
      simp only [f,g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  · rw [card_image_of_injective _ (fun _ _ h ↦ unique (congrArg Prod.fst h)),Int.card_Icc]

end MathlibExt.InformationTheory.CoupledRingTicketMoveBills
