/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Anonymous pair-union deck of three clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan treats approximate counting for DNF formulas.
The anonymous union-size matching problem and the count of admissible overlap diagrams are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnonymousThreeClauseDecks
open Finset

/-- **Seven overlap counts for a proposed assignment of the three pair-union sizes.**
Take three sets of positive literals of sizes $a,b,c$, with total union size $N$.
The sizes $u,v,w$ belong to the unions omitting respectively the first, second and
third clause. The seven nonnegative counts describe first-only, second-only, third-only,
then the pairs omitting respectively the first, second and third, then the triple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan discusses counting assignments satisfying DNF
formulas. This incidence model for the unlabeled union measurements is defined here. -/
def diagram (a b c N u v w : ℤ) (z : Fin 7 → ℤ) :=
  (∀ i,0≤z i) ∧ a=z 0+z 4+z 5+z 6 ∧ b=z 1+z 3+z 5+z 6 ∧ c=z 2+z 3+z 4+z 6 ∧
    N=z 0+z 1+z 2+z 3+z 4+z 5+z 6 ∧ u=N-z 0 ∧ v=N-z 1 ∧ w=N-z 2

/-- **Count all assignments of an anonymous pair-union deck, with their unique overlap tables.**
Order the singleton sizes $a>b>c$. Three differently sized pair unions are indexed
by $0,1,2$ but their missing clause is not labelled. The triple overlap $t$ is fixed
by the decks. Assume the order-independent feasibility checks: $t\ge0$, every union
size is at most $N$ and at most $a+b-t$. For the union omitting the largest clause
one must use a card of size at most $b+c-t$. After that, use a different card of size
at most $a+c-t$. Each assignment of this kind is realized by exactly one nonnegative
seven-cell table. The product formula counts the distinct tables, including zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan treats approximate DNF counting. The anonymous
pair-union assignment criterion and the exact multiplicity of three-clause diagrams are derived
here. -/
theorem census (a b c N : ℤ) (u : Fin 3 → ℤ) (rank : a > b ∧ b > c)
    (distinct : Function.Injective u) :
    let t := N+a+b+c-(u 0+u 1+u 2)
    let small := univ.filter (fun i ↦ u i≤b+c-t); let mid := univ.filter (fun i ↦ u i≤a+c-t)
    0≤t → (∀ i,u i≤N ∧ u i≤a+b-t) →
      ∃ W : Finset (Fin 3 × Fin 3),W.card=small.card*(mid.card-1) ∧
        (∀ i j,(i,j)∈W ↔ ∃ k,i≠j ∧ i≠k ∧ j≠k ∧ ∃ z,diagram a b c N (u i) (u j) (u k) z) ∧
        (∀ i j k,i≠j → i≠k → j≠k → (i,j)∈W → ∃! z,diagram a b c N (u i) (u j) (u k) z) ∧
        ∀ i j k I J K z,diagram a b c N (u i) (u j) (u k) z →
          diagram a b c N (u I) (u J) (u K) z → i=I ∧ j=J ∧ k=K := by
  intro t small mid ht cap
  have sum i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : u i+u j+u k=u 0+u 1+u 2 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  have tables i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      (∃! z,diagram a b c N (u i) (u j) (u k) z) ↔ u i≤b+c-t ∧ u j≤a+c-t := by
    have e := sum i j k ij ik jk; have v := cap i; have w := cap j; have h := cap k
    dsimp only [t] at *; constructor
    · rintro ⟨z,⟨pos,rest⟩,_⟩; have p := pos 3; have q := pos 4; omega
    · intro good; let z : Fin 7 → ℤ := ![N-u i,N-u j,N-u k,b+c-u i-t,a+c-u j-t,a+b-u k-t,t]
      refine ⟨z,⟨?_,?_⟩,?_⟩
      · intro l; fin_cases l <;> dsimp [z,t] <;> omega
      · dsimp [z,t]; omega
      · rintro Z ⟨_,rest⟩; funext l; fin_cases l <;> dsimp [z,t] <;> omega
  let row := fun i ↦ (mid.erase i).image (fun j ↦ (i,j))
  let W := small.biUnion row
  have belongs i j : (i,j)∈W ↔ u i≤b+c-t ∧ u j≤a+c-t ∧ i≠j := by
    simp [W,row,small,mid,ne_comm,and_assoc,and_left_comm]; tauto
  have third (i j : Fin 3) (ne : i≠j) : ∃ k,i≠k ∧ j≠k := by decide +revert
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [show W=small.biUnion row from rfl,card_biUnion]; swap
    · intro i _ j _ ne; apply disjoint_left.mpr; intro p a b
      obtain ⟨x,_,rfl⟩ := mem_image.mp a; obtain ⟨y,_,h⟩ := mem_image.mp b
      exact ne (congrArg Prod.fst h).symm
    · have sub : small⊆mid := by
        intro i hi; have h : u i≤b+c-t := by simpa [small] using hi
        simpa [mid] using (show u i≤a+c-t by omega)
      have each i (hi : i∈small) : (row i).card=mid.card-1 := by
        rw [show row i=(mid.erase i).image (fun j ↦ (i,j)) from rfl,
          card_image_of_injective _ (by intro _ _ eq; exact congrArg Prod.snd eq),
          card_erase_of_mem (sub hi)]
      rw [sum_congr rfl each]; simp
  · intro i j; constructor
    · intro h; obtain ⟨a,b,ij⟩ := (belongs i j).mp h; obtain ⟨k,ik,jk⟩ := third i j ij
      exact ⟨k,ij,ik,jk,((tables i j k ij ik jk).mpr ⟨a,b⟩).exists⟩
    · rintro ⟨k,ij,ik,jk,z,⟨pos,rest⟩⟩; apply (belongs i j).mpr
      have h := sum i j k ij ik jk; have p := pos 3; have q := pos 4; dsimp only [t]; omega
  · intro i j k ij ik jk h; have z := (belongs i j).mp h
    exact (tables i j k ij ik jk).mpr ⟨z.1,z.2.1⟩
  · rintro i j k I J K z ⟨_,r⟩ ⟨_,s⟩
    exact ⟨distinct (by omega),distinct (by omega),distinct (by omega)⟩

end MathlibExt.Combinatorics.AnonymousThreeClauseDecks
