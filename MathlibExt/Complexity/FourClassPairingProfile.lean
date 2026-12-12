/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Combinatorics
open Finset
open scoped BigOperators

/-- **The cut profile of perfect pairings of four equal classes.**
Split four labelled classes of size $k$ into two sides with two classes on each side.
Pairs must join distinct classes. If $j$ pairs stay on the left, exactly $j$ stay on
the right. Encode such a pairing by its four internal endpoint sets, the two bijections
between internal endpoints on each side, and the cross-cut bijection on the unused
labels. For $0\le j\le k$ there are $\binom{k}{j}^4(j!)^2(2(k-j))!$ such pairings.
The relative sizes of consecutive cut profiles satisfy the displayed ratio identity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercises 9.37(b) and 9.38(a), pp. 277–278, use perfect matchings
between distinct parts and ask for the four-part count at size two. The cut profile for
arbitrary equal part sizes is proved here. -/
theorem four_class_pairing_profile (k : ℕ) :
    let E := fun j => {s : Finset (Fin k) // s.card=j}
    let matching := fun j => (a : E j) × (b : E j) × (c : E j) × (d : E j) ×
      (a.val ≃ b.val) × (c.val ≃ d.val) ×
      ((↥(a.valᶜ) ⊕ ↥(b.valᶜ)) ≃ (↥(c.valᶜ) ⊕ ↥(d.valᶜ)))
    let N := fun j => k.choose j^4 * (j.factorial)^2 * (2*(k-j)).factorial
    (∀ a b : ℕ, a≤k → b≤k → 2*(k-a)=2*(k-b) → a=b) ∧
      (∀ j,Nat.card (matching j)=N j) ∧
      ∀ j<k, N (j+1)*(j+1)^2*(2*(k-j))*(2*(k-j)-1)=N j*(k-j)^4 := by
  classical
  intro E matching N
  refine ⟨fun a b ha hb h => by omega,?_,?_⟩
  · intro j
    have subsets : Fintype.card (E j)=k.choose j := by
      let e : E j ≃ ↥((univ : Finset (Fin k)).powersetCard j) :=
        ⟨fun s => ⟨s.val,mem_powersetCard.mpr ⟨subset_univ _,s.property⟩⟩,
         fun s => ⟨s.val,(mem_powersetCard.mp s.property).2⟩,fun _ => rfl,fun _ => rfl⟩
      rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    have internal (a b : E j) : Fintype.card (a.val ≃ b.val)=j.factorial := by
      have ha : Fintype.card a.val=j := (Fintype.card_coe _).trans a.property
      have hb : Fintype.card b.val=j := (Fintype.card_coe _).trans b.property
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (ha.trans hb.symm)),ha]
    have comp (a : E j) : Fintype.card ↥(a.valᶜ)=k-j := by simp [a.property]
    have left (a b : E j) : Fintype.card (↥(a.valᶜ) ⊕ ↥(b.valᶜ))=2*(k-j) := by
      rw [Fintype.card_sum,comp,comp,two_mul]
    have cross (a b c d : E j) : Fintype.card ((↥(a.valᶜ) ⊕ ↥(b.valᶜ)) ≃
        (↥(c.valᶜ) ⊕ ↥(d.valᶜ)))=(2*(k-j)).factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq ((left a b).trans (left c d).symm)),left]
    dsimp only [matching]; rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sigma,Fintype.card_prod,internal,cross,sum_const,card_univ,subsets,
      nsmul_eq_mul,N,Nat.cast_id]; ring
  · intro j hj
    have ch : k.choose (j+1)*(j+1)=k.choose j*(k-j) := Nat.choose_succ_right_eq k j
    have n : 2*(k-j)=2*(k-(j+1))+2 := by omega
    have fac : (2*(k-j)).factorial =
        (2*(k-j))*(2*(k-j)-1)*(2*(k-(j+1))).factorial := by
      rw [n,Nat.factorial_succ,Nat.factorial_succ]; simp; ring
    dsimp only [N]; rw [fac,Nat.factorial_succ]
    let D := j.factorial^2*(2*(k-j))*(2*(k-j)-1)*(2*(k-(j+1))).factorial
    calc _ = D*(k.choose (j+1)*(j+1))^4 := by dsimp only [D]; ring
      _ = _ := by rw [ch]; dsimp only [D]; ring

end MathlibExt.Combinatorics
