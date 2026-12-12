/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

/-- **A counted Walsh butterfly transform.**
On a table of $2^n$ integer entries indexed by binary words, recursively transform the two
halves indexed by the first bit. At every pair of transformed entries write both their sum
and their difference. Return the complete table and a count charging one addition and one
subtraction per pair, counting each half transform only once. The zero-bit case copies the
sole entry and performs no arithmetic.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.12, pp. 36–37, defines the recursive Walsh matrices and asks for
fast multiplication. The integer transform together with its explicit operation counter is
defined here. -/
def walshButterflies : (n : ℕ) → ((Fin n → Bool) → ℤ) → (((Fin n → Bool) → ℤ) × ℕ)
  | 0,f => (f,0)
  | n+1,f =>
    let (left,cl) := walshButterflies n (fun x => f (Fin.cons false x))
    let (right,cr) := walshButterflies n (fun x => f (Fin.cons true x))
    (fun s => if s 0 then left (Fin.tail s)-right (Fin.tail s)
      else left (Fin.tail s)+right (Fin.tail s),
      cl+cr+2*2^n)

/-- **Exact Walsh coefficients and arithmetic count of the butterfly transform.**
For every integer table on $n$ input bits, the counted transform uses exactly $n2^n$
additions and subtractions in total. At each binary mask it returns the sum of the input
values multiplied by the mask parity, with a factor of minus one for each position where
both the input and mask are true. Dividing each returned sum by $2^n$ yields its uniform
Fourier coefficient. The count does not model indexing, storage or elapsed time.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 1.12(a–d), pp. 36–37, asks for the coefficient interpretation and
an algorithm using $n2^n$ additions and subtractions. The correctness and exact operation
count of the given integer implementation are proved here. -/
theorem walsh_butterfly_cost (n : ℕ) (f : (Fin n → Bool) → ℤ) :
    (walshButterflies n f).2 = n*2^n ∧ ∀ s, (walshButterflies n f).1 s =
      ∑ x : Fin n → Bool, f x * ∏ i, if s i && x i then (-1:ℤ) else 1 := by
  induction n with
  | zero =>
    constructor
    · rfl
    · intro s
      have eq : ∀ x : Fin 0 → Bool, f x=f s := fun x => congrArg f (Subsingleton.elim _ _)
      simp [walshButterflies,eq]
  | succ n ih =>
    let u x := f (Fin.cons false x); let v x := f (Fin.cons true x)
    have l := ih u; have r := ih v
    constructor
    · change (walshButterflies n u).2 + (walshButterflies n v).2 + 2*2^n = _
      rw [l.1,r.1,pow_succ]; ring
    intro s
    let F (x : Fin (n+1) → Bool) := f x*∏ i, if s i && x i then (-1:ℤ) else 1
    have parts : (∑ x,F x) = (∑ x : Fin n → Bool,F (Fin.cons false x))+
        ∑ x : Fin n → Bool,F (Fin.cons true x) := by
      let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
      rw [← e.sum_comp F,Fintype.sum_prod_type,Fintype.sum_bool]; rw [add_comm]; rfl
    change (if s 0 then (walshButterflies n u).1 (Fin.tail s)-(walshButterflies n v).1 (Fin.tail s)
      else (walshButterflies n u).1 (Fin.tail s)+(walshButterflies n v).1 (Fin.tail s)) = ∑ x,F x
    rw [parts,l.2,r.2]; dsimp only [F,u,v]; simp_rw [Fin.prod_univ_succ]
    cases h : s 0 <;> simp [Fin.tail,sub_eq_add_neg]

end MathlibExt.Complexity
