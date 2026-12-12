/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Anonymous cross-bank pair observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and received symbols, pp. 132–134. Vadhan describes symbol observations of
codewords. The anonymous cross-bank readout and its exact collision count are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AnonymousBankPairingCount
variable {A I : Type*} [DecidableEq A]

/-- **Oriented change tag.** An unchanged symbol has a single null tag, regardless
of its value. Otherwise record the old and new symbols in that order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and received symbols, pp. 132–134. Vadhan describes codes over symbol alphabets.
These tags compare two candidate words under anonymous pair observations. -/
def tag (x y : A) : Option (A × A) := if x=y then none else some (x,y)

/-- **Number of pairings that hide a change of words.** Let a permutation pair
left and right sites of two finite banks. At each left index retain the two symbols but
not their order. For two candidate words on each bank, take ordinary change tags on the
left and reversed change tags on the right. When some tag multiplicity differs no
pairing can hide the change. Otherwise the number of hiding permutations is the product
of the factorials of the left tag multiplicities, including the unchanged class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and received symbols, pp. 132–134. Vadhan treats received code symbols. The
anonymous pair protocol and enumeration of hiding matchings are proved here. -/
theorem count [Fintype I] [DecidableEq I] [Fintype A] (x y u v : I → A) :
    let L := fun i ↦ tag (x i) (u i); let R := fun j ↦ tag (v j) (y j)
    let same := fun (e : Equiv.Perm I) ↦ ∀ i,(x i=u i ∧ y (e i)=v (e i)) ∨
      (x i=v (e i) ∧ y (e i)=u i)
    let c := fun (g : I → Option (A × A)) t ↦ Fintype.card {i // g i=t}
    Fintype.card {e : Equiv.Perm I // same e}=
      if ∀ t,c L t=c R t then ∏ t,(c L t).factorial else 0 := by
  classical
  intro L R same c
  have tags (a b d f : A) : tag a d=tag f b ↔ (a=d ∧ b=f) ∨ (a=f ∧ b=d) := by
    dsimp [tag]; split_ifs <;> simp_all <;> grind
  have ok (e : Equiv.Perm I) : same e ↔ ∀ i,L i=R (e i) := by
    dsimp only [same,L,R]; simp_rw [tags]
  let F := fun (g : I → Option (A × A)) t ↦ {i : I // g i=t}
  let C := {e : Equiv.Perm I // same e}
  let split (e : C) (t : Option (A × A)) : F L t ≃ F R t := e.val.subtypeEquiv (fun i ↦ by
    change L i=t ↔ R (e.val i)=t; rw [(ok e.val).mp e.property i])
  let join (h : ∀ t,F L t ≃ F R t) : Equiv.Perm I := Equiv.ofFiberEquiv h
  have jo (h : ∀ t,F L t ≃ F R t) i : L i=R (join h i) := (h (L i) ⟨i,rfl⟩).property.symm
  let eqv : C ≃ (∀ t,F L t ≃ F R t) :=
    { toFun := split
      invFun := fun h ↦ ⟨join h,(ok _).mpr (jo h)⟩
      left_inv := by intro e; apply Subtype.ext; ext i; rfl
      right_inv := by intro h; funext t; ext i; obtain ⟨k,hk⟩ := i; subst t; rfl }
  change Fintype.card C=_; rw [Fintype.card_congr eqv,Fintype.card_pi]
  split_ifs with eq
  · apply Finset.prod_congr rfl; intro t _
    let e : F L t ≃ F R t := (Fintype.card_eq.mp (eq t)).some
    exact Fintype.card_equiv e
  · push Not at eq; obtain ⟨t,ne⟩ := eq
    apply Finset.prod_eq_zero (Finset.mem_univ t); rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ ne (Fintype.card_congr e)⟩

end MathlibExt.InformationTheory.AnonymousBankPairingCount
