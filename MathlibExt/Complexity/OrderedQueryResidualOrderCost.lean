/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Canonical residual widths and their optimization over variable order -/

@[expose] public section
namespace ResidualOrder
open Finset

/-- **Restriction fixes the coordinates already queried and leaves the others available.**
A residual is represented on the original cube; its value ignores the completion bits at
fixed coordinates. This permits direct equality comparisons between residual functions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.4.4, deterministic leveled branching programs, pp. 247–248,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes leveled branching
programs. Defined here. -/
def res {I : Type*} [DecidableEq I] (f : (I → Bool) → Bool) (S : Finset I) (x y : I → Bool) :=
  f (fun i => if i ∈ S then x i else y i)

/-- **The width at a cut is the number of distinct residual truth tables at that cut.**
States that compute the same function of the remaining inputs can share a name.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.4.4, deterministic leveled branching programs, pp. 247–248,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines widths of leveled
programs. Defined here. -/
def width {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) (S : Finset I) :=
  (univ.image (res f S)).card

/-- **An order is charged for every complete layer, including the last one.**
This cost never skips a variable or merges nodes of different layers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.4.4, deterministic leveled branching programs, pp. 247–248,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes leveled
branching-program size. Defined here. -/
def cost {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) (S : Finset I) :
    List I → Nat
  | [] => width f S | i::xs => width f S+cost f (insert i S) xs

/-- **The subset recurrence chooses the next variable minimizing the remaining width sum.**
With fuel at least the size of the remaining set every variable is chosen once. If the
set is empty the terminal layer is still charged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.4.4, deterministic leveled branching programs, pp. 247–248,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the layered model.
Defined here. -/
def best {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :
    Nat → Finset I → Finset I → Nat
  | 0,S,_ => width f S
  | n+1,S,T => width f S+if h : T.Nonempty then
      T.inf' h (fun i => best f n (insert i S) (T.erase i)) else 0

/-- **The residual widths are individually sharp and the least complete order cost is attained.**
An exact decoder at a cut takes the current state and remaining input. The evaluated bit
can update the canonical residual without referring back to earlier inputs. For a fixed
queried set and disjoint remaining set, a minimizing permutation attains the subset
recurrence. Counting nodes by layers includes the terminal layer's distinct verdicts.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.4.4, deterministic leveled branching programs, pp. 247–248,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines deterministic
leveled branching programs. Proved here. -/
theorem optimal {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) (S T : Finset I)
    :
    (∀ k,(∃ (enc : (I → Bool) → Fin k) (dec : Fin k → (I → Bool) → Bool),
      ∀ x y,dec (enc x) y=res f S x y) ↔ width f S≤k) ∧
    (∀ i ∉ S,∀ x y,res f (insert i S) x y=res f S x (Function.update y i (x i))) ∧
    IsLeast {v | ∃ xs : List I,xs.Nodup ∧ xs.toFinset=T ∧ cost f S xs=v} (best f T.card S T) := by
  classical
  constructor
  · intro k; let R := univ.image (res f S); constructor
    · rintro ⟨enc,dec,ok⟩; have sub : R ⊆ univ.image dec := by
        intro h m; obtain ⟨x,_,rfl⟩ := mem_image.mp m
        exact mem_image.mpr ⟨enc x,mem_univ _,funext fun y => ok x y⟩
      apply (card_le_card sub).trans; simpa using (card_image_le (s:=univ) (f:=dec))
    · intro le; have room : Fintype.card R≤Fintype.card (Fin k) := by
        rw [Fintype.card_coe,Fintype.card_fin]; exact le
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
      let enc (x : I → Bool) := e ⟨res f S x,mem_image_of_mem _ (mem_univ _)⟩
      refine ⟨enc,fun j => if h : ∃ r,e r=j then h.choose.val else fun _ => false,?_⟩
      intro x y; let r : R := ⟨res f S x,mem_image_of_mem _ (mem_univ _)⟩
      have h : ∃ v,e v=enc x := ⟨r,rfl⟩
      dsimp only; rw [dite_eq_left h]
      have eq : h.choose=r := e.injective h.choose_spec; rw [eq]
  constructor
  · intro i _ x y; unfold res; congr 1; funext j; by_cases e : j=i <;> simp_all
  · have law (n : Nat) (P R : Finset I) (room : R.card≤n) :
        IsLeast {v | ∃ xs : List I,xs.Nodup ∧ xs.toFinset=R ∧ cost f P xs=v} (best f n P R) := by
      induction n generalizing P R with
      | zero => have empty : R=∅ := Finset.card_eq_zero.mp (by omega); subst R
                simp [best,cost,IsLeast,lowerBounds]
      | succ n ih =>
        by_cases h : R.Nonempty
        · let F (i : I) := best f n (insert i P) (R.erase i)
          have e : best f (n+1) P R=width f P+R.inf' h F := by simp [best,h,F]
          obtain ⟨i,hi,minEq⟩ := exists_mem_eq_inf' h F
          have smaller (j : I) (hj : j ∈ R) : (R.erase j).card≤n := by
            rw [card_erase_of_mem hj]; omega
          obtain ⟨xs,nd,set,cs⟩ := (ih (insert i P) (R.erase i) (smaller i hi)).1
          constructor
          · refine ⟨i::xs,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
            · intro m; have := List.mem_toFinset.mpr m; rw [set] at this; simp at this
            · simp [set,hi]
            · simp [cost,cs,e,minEq,F]
          · rintro v ⟨xs,nd,set,rfl⟩; cases xs with
            | nil => have no : R=∅ := set.symm; exact (h.ne_empty no).elim
            | cons j xs =>
              have jR : j ∈ R := set ▸ List.mem_toFinset.mpr List.mem_cons_self
              have rest : xs.toFinset=R.erase j := by rw [←set]; simp [(List.nodup_cons.mp nd).1]
              have low := (ih (insert j P) (R.erase j) (smaller j jR)).2
                ⟨xs,(List.nodup_cons.mp nd).2,rest,rfl⟩
              rw [e,cost]; exact Nat.add_le_add_left ((inf'_le F jR).trans low) _
        · have empty := not_nonempty_iff_eq_empty.mp h; subst R
          simp [best,cost,IsLeast,lowerBounds]
    exact law _ S T le_rfl

end ResidualOrder
