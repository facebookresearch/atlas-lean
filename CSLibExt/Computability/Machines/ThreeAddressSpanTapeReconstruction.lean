/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Unanchored tape layouts from three-address spans -/

@[expose] public section
namespace TripleSeek
open Finset

/-- **A three-address reading retains only the distance from the least to the greatest position.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The named-triple observation is local. Defined here. -/
def span {I : Type*} (x : I → ℤ) (a b c : I) :=
  max (x a) (max (x b) (x c))-min (x a) (min (x b) (x c))

/-- **Five named addresses suffice to remove every ambiguity except translation and reflection.**
There are finitely many names. Every unordered triple of different names is read; pair distances,
sorted order,
and endpoint identities are unsupplied. Four distinct addresses do not suffice in
general. The observation equivalence allows coincident addresses as well, although
the four-address counterexample does not need any coincident entries.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. The triple-span inverse and sharp cutoff are local. Proved here. -/
theorem layouts {I : Type*} [Fintype I] (many : 5 ≤ Fintype.card I)
    (x y : I → ℤ) :
    ((∀ a b c,a≠b → b≠c → a≠c → span x a b c=span y a b c) ↔
      (∃ d,∀ i,y i=x i+d) ∨ (∃ d,∀ i,y i=d-x i)) ∧
      ∃ u v : Fin 4 → ℤ,Function.Injective u ∧ Function.Injective v ∧
        (∀ a b c,a≠b → b≠c → a≠c → span u a b c=span v a b c) ∧ |u 0-u 1|≠|v 0-v 1| := by
  classical
  let err := fun a b => |x a-x b|-|y a-y b|
  have sym a b : err a b=err b a := by simp only [err,abs_sub_comm (x a),abs_sub_comm (y a)]
  have triangle (f : I → ℤ) a b c : |f a-f b|+|f b-f c|+|f c-f a|=2*span f a b c := by
    dsimp [span]; simp only [abs_eq_max_neg]; omega
  have spare (S : Finset I) (small : S.card≤4) : ∃ i,i ∉ S := by
    by_contra! h; have eq := eq_univ_of_forall h; rw [eq,card_univ] at small; omega
  constructor
  · constructor
    · intro obs
      have sum a b c (ab : a≠b) (bc : b≠c) (ac : a≠c) : err a b+err b c+err c a=0 := by
        have e := obs a b c ab bc ac; dsimp only [err]; linarith [triangle x a b c,triangle y a b c]
      have same a b (ab : a≠b) c (ac : a≠c) (bc : b≠c) : err a c=err b c := by
        have small3 (i j k : I) : ({i,j,k} : Finset I).card≤3 := by
          have b := card_le_two (a:=j) (b:=k); have c := card_insert_le i ({j,k} : Finset I); omega
        obtain ⟨d,dm⟩ := spare {a,b,c} ((small3 ..).trans (by decide : 3≤4))
        obtain ⟨e,em⟩ := spare {a,b,c,d} (by
          have := small3 b c d; have := card_insert_le a ({b,c,d} : Finset I); omega)
        simp only [mem_insert,mem_singleton,not_or] at dm em
        have diff i j (ai : a≠i) (aj : a≠j) (bi : b≠i) (bj : b≠j) (ij : i≠j) :
            err a i-err b i= -(err a j-err b j) := by
          have h := sum a i j ai ij aj; have f := sum b i j bi ij bj; rw [sym j a] at h
          rw [sym j b] at f; linarith
        have cd := diff c d ac (Ne.symm dm.1) bc (Ne.symm dm.2.1) (Ne.symm dm.2.2)
        have ce := diff c e ac (Ne.symm em.1) bc (Ne.symm em.2.1) (Ne.symm em.2.2.1)
        have de := diff d e (Ne.symm dm.1) (Ne.symm em.1) (Ne.symm dm.2.1)
          (Ne.symm em.2.1) (Ne.symm em.2.2.2)
        omega
      have distances a b : |x a-x b|=|y a-y b| := by
        by_cases ab : a=b; · simp [ab]
        obtain ⟨c,cm⟩ := spare {a,b} (by have := card_le_two (a:=a) (b:=b); omega)
        simp only [mem_insert,mem_singleton,not_or] at cm
        have h := sum a b c ab (Ne.symm cm.2) (Ne.symm cm.1)
        have l := same c a cm.1 b cm.2 ab; have r := same b c (Ne.symm cm.2) a (Ne.symm ab) cm.1
        rw [sym c b] at l; rw [sym b a] at r
        exact sub_eq_zero.mp (show err a b=0 by omega)
      obtain ⟨a,_⟩ := spare ∅ (by simp); by_cases all' : ∀ i,x i=x a
      · left; refine ⟨y a-x a,?_⟩; intro i; have e := distances i a; rw [all' i] at e ⊢
        simp only [abs_eq_max_neg] at e; omega
      · obtain ⟨b,ne⟩ := Classical.not_forall.mp all'; have eq := distances b a
        simp only [abs_eq_max_neg] at eq
        by_cases plus : y b-y a=x b-x a
        · left; refine ⟨y a-x a,?_⟩; intro i; have f := distances i a; have g := distances i b
          simp only [abs_eq_max_neg] at f g; omega
        · right; refine ⟨y a+x a,?_⟩; intro i; have f := distances i a; have g := distances i b
          simp only [abs_eq_max_neg] at f g; omega
    · rintro (⟨d,h⟩|⟨d,h⟩) a b c _ _ _ <;> dsimp only [span] <;> simp_rw [h] <;> omega
  · let u : Fin 4 → ℤ := fun i => i.val
    let v : Fin 4 → ℤ := fun i => if i=0 then 3 else if i=3 then 0 else i.val
    refine ⟨u,v,?_,?_,?_,?_⟩ <;> decide

end TripleSeek
