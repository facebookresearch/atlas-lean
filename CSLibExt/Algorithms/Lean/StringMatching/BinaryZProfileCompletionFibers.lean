/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.StringMatching.ZAlgorithm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Completing a binary longest-prefix profile -/

@[expose] public section
namespace ZFiber
open Finset Cslib.Algorithms.Lean.StringMatching

/-- **The profile reads the longest prefix match at each offset of a binary word.**
At offset zero it records the full length, following the forward algorithm's convention.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices, prefixes and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word positions and prefix relations. Defined here. -/
def profile {n : Nat} (w : Fin n → Bool) (i : Fin n) := (computeZ (Vector.ofFn w)).ret[i.val]

/-- **Compared positions include the first mismatch as well as every successful prefix comparison.**
Out-of-range positions are not vertices. At the end of the suffix no mismatch is recorded.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices, prefixes and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed comparisons of words. Defined here. -/
def Linked {n : Nat} (seen : Finset (Fin n)) (z : Fin n → Nat) (p q : Fin n) :=
  ∃ i ∈ seen,p.val≤z i ∧ q.val=i.val+p.val

/-- **One independent bit flip per component parametrizes exactly the words with a given profile.**
Observe selected entries of the array of one binary word. Join each pair of compared
positions, including the first mismatch whenever it exists, and ignore edge directions.
Another word has the same observed entries exactly when its bit differences from the given
word are constant on each component. The number of realizations is two to the number
of components; the empty word gives a single realization.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices, prefixes and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the word-prefix setting. Proved here. -/
theorem completions {n : Nat} (x : Fin n → Bool) (seen : Finset (Fin n)) :
    let C := Quotient (Relation.EqvGen.setoid (Linked seen (profile x)))
    let key : Fin n → C := Quotient.mk _
    let fits := fun y => ∀ i ∈ seen,profile y i=profile x i
    let F := {y : Fin n → Bool // fits y}
    (∀ y,fits y ↔ ∀ p q,key p=key q → xor (x p) (y p)=xor (x q) (y q)) ∧
    Nonempty (F ≃ (C → Bool)) ∧ Nat.card F=2^Nat.card C := by
  classical
  intro C key fits F
  have spec (w : Fin n → Bool) (i : Fin n) (k : Nat) : k≤profile w i ↔ k≤n-i.val ∧
      ∀ p q : Fin n,p.val<k → q.val=i.val+p.val → w p=w q := by
    rw [profile,computeZ_prefix_iff]; constructor
    · rintro ⟨bound,eq⟩; refine ⟨bound,?_⟩; intro p q pk e
      have le : p.val<((Vector.ofFn w).toList.take k).length := by simp; omega
      have h := congrArg (fun a : List Bool => a[p.val]?) eq
      simp [List.getElem?_drop,pk,←e] at h; simpa using h
    · rintro ⟨bound,all'⟩; refine ⟨bound,List.ext_getElem ?_ ?_⟩
      · simp; omega
      · intro j h1 h2; have jn : j<n := by simp at h1; omega
        have jk : j<k := by simp at h1; omega
        have sn : i.val+j<n := by omega
        simpa using all' ⟨j,jn⟩ ⟨i.val+j,sn⟩ jk rfl
  have limit (w : Fin n → Bool) i : profile w i≤n-i.val := ((spec w i _).1 le_rfl).1
  have exact' (w : Fin n → Bool) (i p q : Fin n) (pq : q.val=i.val+p.val)
      (pfit : p.val≤profile w i) :
      (w p=w q ↔ p.val<profile w i) := by
    constructor
    · intro eq; by_contra! no; let k := profile w i
      have kk : p.val=k := le_antisymm pfit no; have kn := q.isLt
      have plus : k+1≤profile w i := (spec ..).2 ⟨by omega,?_⟩
      · omega
      · intro a b ak ab; by_cases last : a.val=k
        · have ap : a=p := Fin.ext (by omega); have bq : b=q := Fin.ext (by omega)
          simpa [ap,bq] using eq
        · apply ((spec w i _).1 le_rfl).2 a b (by omega) ab
    · exact fun h => ((spec w i _).1 le_rfl).2 _ _ h pq
  have compare (y : Fin n → Bool) : fits y ↔
      ∀ p q,Linked seen (profile x) p q → (x p=x q ↔ y p=y q) := by
    constructor
    · intro e p q ⟨i,im,pfit,pq⟩; have ei := e i im
      rw [exact' x i p q pq pfit,exact' y i p q pq (ei ▸ pfit),ei]
    · intro h i im; apply le_antisymm
      · by_contra! lt; have kn := limit y i
        have pn : profile x i<n := by omega
        have qn : i.val+profile x i<n := by omega
        let p : Fin n := ⟨profile x i,pn⟩; let q : Fin n := ⟨i.val+profile x i,qn⟩
        have hx := exact' x i p q rfl le_rfl
        have hy := ((spec y i _).1 le_rfl).2 p q lt rfl
        have bad := (h p q ⟨i,im,le_rfl,rfl⟩).2 hy; exact (Nat.lt_irrefl _ (hx.1 bad))
      · apply (spec ..).2; refine ⟨limit x i,?_⟩; intro p q pk pq
        exact (h p q ⟨i,im,pk.le,pq⟩).1 (((spec x i _).1 le_rfl).2 _ _ pk pq)
  have flip (a b c d : Bool) : (a=b ↔ c=d) ↔ xor a c=xor b d := by decide +revert
  have law (y : Fin n → Bool) : fits y ↔ ∀ p q,key p=key q → xor (x p) (y p)=xor (x q) (y q) := by
    rw [compare]; constructor
    · intro ok p q h; have eqv := Quotient.exact h
      clear h; induction eqv with
      | rel a b e => exact (flip ..).1 (ok a b e)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i j => exact i.trans j
    · intro ok p q e; exact (flip ..).2 (ok p q (Quotient.sound (Relation.EqvGen.rel _ _ e)))
  let e : F ≃ (C → Bool) := {
    toFun := fun y => Quotient.lift (fun i => xor (x i) (y.val i))
      (fun i j h => (law _).1 y.property i j (Quotient.sound h))
    invFun := fun g => ⟨fun i => xor (x i) (g (key i)),(law _).2 (by
      intro i j h; simp [h])⟩
    left_inv := by intro y; apply Subtype.ext; funext i
                   change xor (x i) (xor (x i) (y.val i))=_; simp
    right_inv := by intro g; funext c; induction c using Quotient.inductionOn with
                    | _ i => change xor (x i) (xor (x i) (g (key i)))=g (key i); simp }
  let _ : Fintype C := Fintype.ofFinite C
  refine ⟨law,⟨e⟩,?_⟩; rw [Nat.card_congr e]; simp [Nat.card_eq_fintype_card]

/-- **The full profile of a nonempty binary word leaves exactly a global complement choice.**
Even a mismatch at the first comparison tells whether a position differs from position
zero. Thus the complement is invisible, but no other binary relabeling remains.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices, prefixes and factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word positions and prefixes. Proved here. -/
theorem full {n : Nat} (x y : Fin (n + 1) → Bool) :
    profile y=profile x ↔ y=x ∨ y=(fun i => !(x i)) := by
  have law := (completions x Finset.univ).1 y
  constructor
  · intro eq; have same := law.1 (fun i _ => congrFun eq i)
    have agree (i : Fin (n + 1)) : xor (x 0) (y 0)=xor (x i) (y i) := by
      apply same; apply Quotient.sound; apply Relation.EqvGen.rel
      exact ⟨i,Finset.mem_univ _,Nat.zero_le _,by simp⟩
    by_cases h : x 0=y 0
    · left; funext i; have a := agree i; cases e : x i <;> cases f : y i <;> simp_all
    · right; funext i; have a := agree i
      cases c : x 0 <;> cases d : y 0 <;> cases e : x i <;> cases f : y i <;> simp_all
  · rintro (rfl|rfl); · rfl
    funext i; apply law.2 _ i (Finset.mem_univ _); intro p q _; simp

end ZFiber
