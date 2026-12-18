/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Edit enumerator for transitions respecting a state partition -/

@[expose] public section
namespace QuotientRepair
open Finset

/-- **An admissible table sends every row to a single block of destination states.**
A row groups concrete entries having the same source block and input letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transition tables. The partition condition is local. Defined here. -/
abbrev Admissible {I J Q B : Type*} (row : I → J) (tag : Q → B) (v : I → Q) :=
  ∀ i k,row i=row k → tag (v i)=tag (v k)

/-- **The edit enumerator factors by rows, retaining every concrete legal redirection.**
For finite tables, use weight one for leaving an entry intact and weight $x$ for changing its
destination.
A target block containing the old destination offers one free choice and charges for
all the others. In any other block every choice is charged. Sum over candidate blocks
within a row and multiply over rows. Every row is occupied, so a legal table counts once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite transitions. The repair enumeration is local. Proved here. -/
theorem count {I J Q B : Type*} [Fintype I] [Fintype J] [Fintype Q] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq Q] [DecidableEq B]
    (row : I → J) (pick : J → I) (rep : ∀ j, row (pick j) = j) (tag : Q → B) (old : I → Q)
    (x : Nat) :
    let fiber := fun b => univ.filter (fun q => tag q=b)
    let edit := fun (i : I) (q : Q) => if old i=q then 1 else x
    (∑ v : I → Q,if Admissible row tag v then ∏ i,edit i (v i) else 0) =
      ∏ j, ∑ b, ∏ i ∈ univ.filter (fun i => row i=j),
        if tag (old i)=b then 1+((fiber b).card-1)*x else (fiber b).card*x := by
  classical
  intro fiber edit
  let t := fun (i : I) (b : B) (q : Q) => if tag q=b then edit i q else 0
  have localSum i b : (∑ q,t i b q)=
      if tag (old i)=b then 1+((fiber b).card-1)*x else (fiber b).card*x := by
    change (∑ q,if tag q=b then edit i q else 0)=_; rw [←sum_filter]
    change (∑ q ∈ fiber b,edit i q)=_
    by_cases h : tag (old i)=b
    · rw [ite_eq_left h]; have m : old i ∈ fiber b := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [←sum_erase_add _ _ m]; have a := sum_const_nat (s:=(fiber b).erase (old i))
        (f:=edit i) (m:=x) (fun q h => ite_eq_right (ne_of_mem_erase h).symm)
      rw [a,card_erase_of_mem m]; simp [edit,add_comm]
    · rw [ite_eq_right h]; apply sum_const_nat; intro q m
      apply ite_eq_right; rintro rfl; exact h (mem_filter.mp m).2
  have factor (v : I → Q) : (∑ b : J → B,∏ i,t i (b (row i)) (v i))=
      if Admissible row tag v then ∏ i,edit i (v i) else 0 := by
    let f := fun j => tag (v (pick j))
    have van (b : J → B) (bad : ¬∀ i,tag (v i)=b (row i)) : (∏ i,t i (b (row i)) (v i))=0 := by
      obtain ⟨i,h⟩ := not_forall.mp bad; exact prod_eq_zero (mem_univ i) (ite_eq_right h)
    by_cases h : Admissible row tag v
    · rw [ite_eq_left h,sum_eq_single f]
      · apply prod_congr rfl; intro i _; exact ite_eq_left (h _ _ (rep _).symm)
      · intro b _ ne; apply van; intro all'; apply ne; funext j
        simpa [rep,f] using (all' (pick j)).symm
      · simp
    · rw [ite_eq_right h]; apply sum_eq_zero; intro b _; apply van; intro ok
      exact h (fun i k e => (ok i).trans ((congrArg b e).trans (ok k).symm))
  simp_rw [←localSum]; rw [Fintype.prod_sum]
  have group (b : J → B) :
      (∏ j,∏ i ∈ univ.filter (fun i => row i=j),∑ q,t i (b j) q)=
        ∏ i,∑ q,t i (b (row i)) q := by
    rw [←prod_fiberwise univ row (fun i => ∑ q,t i (b (row i)) q)]
    apply prod_congr rfl; intro j _; apply prod_congr rfl; intro i m; rw [(mem_filter.mp m).2]
  simp_rw [group,Fintype.prod_sum]; rw [sum_comm]; exact sum_congr rfl (fun v _ => (factor v).symm)

end QuotientRepair
