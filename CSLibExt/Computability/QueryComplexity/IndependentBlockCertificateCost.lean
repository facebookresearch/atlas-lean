/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.QueryComplexity.Measures
import Mathlib.Tactic

/-! # Pointwise certificate costs in a disjoint block composition -/

@[expose] public section
namespace BlockCert
open Finset Cslib Cslib.QueryComplexity

/-- **A blockwise support forces the composite output at the indicated input.**
The $i$-th block has its own coordinates and Boolean rule. Agreeing on the support
means agreement within each block, with no cross-block constraints on completions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines Boolean certificates.
Defined here. -/
def Forces {m : Nat} {n : Fin m → Nat} (f : BooleanFunction m)
    (g : (i : Fin m) → BooleanFunction (n i))
    (x : (i : Fin m) → BitString (n i)) (S : (i : Fin m) → Finset (Fin (n i))) :=
  ∀ y : (i : Fin m) → BitString (n i),(∀ i j,j ∈ S i → y i j=x i j) →
    f (fun i => g i (y i))=f (fun i => g i (x i))

/-- **A block is fixed if its local queried bits already certify its inner Boolean value.**
A constant inner rule is fixed even by the empty set.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines a certificate at a
fixed input. Defined here. -/
def fixed {m : Nat} {n : Fin m → Nat} (g : (i : Fin m) → BooleanFunction (n i))
    (x : (i : Fin m) → BitString (n i)) (S : (i : Fin m) → Finset (Fin (n i))) :=
  univ.filter (fun i => IsCertificate (g i) (x i) (S i))

/-- **The exact composite certificate cost is the least weighted outer certificate cost.**
The weight of a block is the smallest number of its bits sufficient to fix its value at
the given input. Every composite support is characterized by the outer coordinates it
fixes. The two minima are attained, including for zero-length or constant blocks. This
pointwise identity need not express a product of worst-case complexities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines certificate
complexity. Proved here. -/
theorem composition {m : Nat} {n : Fin m → Nat} (f : BooleanFunction m)
    (g : (i : Fin m) → BooleanFunction (n i)) (x : (i : Fin m) → BitString (n i)) :
    let z := fun i => g i (x i)
    let weight := fun i => certificateComplexityAt (g i) (x i)
    (∀ S,Forces f g x S ↔ IsCertificate f z (fixed g x S)) ∧
    ∃ k,IsLeast {v | ∃ T,IsCertificate f z T ∧ (∑ i ∈ T,weight i)=v} k ∧
      IsLeast {v | ∃ S,Forces f g x S ∧ (∑ i,(S i).card)=v} k := by
  classical
  intro z weight
  have test (S) : Forces f g x S ↔ IsCertificate f z (fixed g x S) := by
    constructor
    · intro h b agree
      have chooseBlock (i : Fin m) : ∃ y : BitString (n i),(∀ j ∈ S i,y j=x i j) ∧ g i y=b i := by
        by_cases same : b i=z i
        · exact ⟨x i,fun _ _ => rfl,same.symm⟩
        · have no : ¬IsCertificate (g i) (x i) (S i) := fun c => same (agree i (by simp [fixed,c]))
          unfold IsCertificate at no; push Not at no; obtain ⟨y,keep,diff⟩ := no
          refine ⟨y,keep,?_⟩; change b i≠g i (x i) at same
          cases a : g i (x i) <;> cases q : g i y <;> cases v : b i <;> simp_all
      choose y keep val using chooseBlock
      rw [←show (fun i => g i (y i))=b by funext i; exact val i]; exact h y keep
    · intro outer y agree; apply outer; intro i m; exact (mem_filter.mp m).2 (y i) (agree i)
  let C := univ.filter (IsCertificate f z)
  obtain ⟨T,tm,low⟩ := exists_min_image C (fun T => ∑ i ∈ T,weight i)
    (filter_isCertificate_nonempty f z)
  have ht : IsCertificate f z T := (mem_filter.mp tm).2
  let k := ∑ i ∈ T,weight i
  have bound (S) (h : Forces f g x S) : k≤∑ i,(S i).card := calc
    k ≤ ∑ i ∈ fixed g x S,weight i := low _ (mem_filter.mpr ⟨mem_univ _,(test _).1 h⟩)
    _ ≤ ∑ i ∈ fixed g x S,(S i).card :=
      sum_le_sum (fun i m => certificateComplexityAt_le (mem_filter.mp m).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  choose opt cert price using fun i => exists_isCertificate_card_eq (g i) (x i)
  let localS (i : Fin m) := if i ∈ T then opt i else ∅
  have good : Forces f g x localS := (test _).2 (by
    intro b hb; apply ht; intro i im; apply hb; simp [fixed,localS,im,cert i])
  have bill : (∑ i,(localS i).card)=k := by
    have each (i) : (localS i).card=if i ∈ T then weight i else 0 := by
      by_cases m : i ∈ T <;> simp [localS,m,weight,price]
    simp_rw [each]; rw [←sum_filter]; simp [k]
  refine ⟨test,k,⟨⟨T,ht,rfl⟩,?_⟩,⟨localS,good,bill⟩,?_⟩
  · rintro _ ⟨V,c,rfl⟩; exact low V (mem_filter.mpr ⟨mem_univ _,c⟩)
  · rintro _ ⟨S,h,rfl⟩; exact bound S h

end BlockCert
