/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Exact variable-order costs for shared nontrivial Boolean residuals -/

@[expose] public section
namespace ResidualNodes
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **A residual freezes a read set to the values of a prefix assignment.**
The other bits come from a new input. Prefix assignments that compute equal functions
are identified rather than charged separately.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean functions.
The frozen-coordinate residual is local. Defined here. -/
def freeze (f : Finset I → Bool) (S v : Finset I) := fun x => f ((v ∩ S) ∪ (x \ S))

/-- **The child pair records the two restrictions at the next tested bit.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean tests. The
child key is local. Defined here. -/
def children (g : Finset I → Bool) (i : I) :=
  (fun x : Finset I => g (x.erase i),fun x : Finset I => g (insert i x))

open scoped Classical in
/-- **The charge counts distinct pairs of unequal children in one layer.**
Nodes sharing both children are stored once; a redundant test with two equal children
reuses the child and stores no test node.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean
computations. This reduced-layer bill is local. Defined here. -/
noncomputable def charge (f : Finset I → Bool) (S : Finset I) (i : I) :=
  let L := univ.image (freeze f S)
  ((L.image (fun g => children g i)).filter (fun p => p.1 ≠ p.2)).card

/-- **The order bill adds its layer charges while advancing the read set.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean queries. The
order-dependent total is local. Defined here. -/
noncomputable def bill (f : Finset I → Bool) (S : Finset I) : List I → Nat
  | [] => 0 | i::w => charge f S i+bill f (insert i S) w

open scoped Classical in
/-- **A subset recurrence attains the minimum total reduced bill over variable orders.**
Splitting a residual into its ordered child pair is injective, so exactly one node
is charged per distinct prefix residual that depends on the next variable. Both
restrictions belong to the next residual layer. For a nonempty unread set choose a
next variable and add the optimum after its removal, taking the least such sum.
The empty suffix has bill zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean functions. The
shared-node charge and order optimization are local. Proved here. -/
theorem optimal (f : Finset I → Bool) :
    let L := fun S => univ.image (freeze f S)
    let best := fun (S : Finset I) => ((Sᶜ.toList.permutations.map (bill f S)).min?).getD 0
    (∀ S i,charge f S i=((L S).filter (fun g => (children g i).1 ≠ (children g i).2)).card) ∧
      (∀ S i,i ∉ S → ∀ g ∈ L S,
        (children g i).1 ∈ L (insert i S) ∧ (children g i).2 ∈ L (insert i S)) ∧
      (∀ S,IsLeast {b | ∃ w : List I,w.Nodup ∧ w.toFinset=Sᶜ ∧ bill f S w=b} (best S)) ∧
      best univ=0 ∧ ∀ S,(h : Sᶜ.Nonempty) →
        best S=Sᶜ.inf' h (fun i => charge f S i+best (insert i S)) := by
  classical
  intro L best
  have inject i : Function.Injective (fun g : Finset I → Bool => children g i) := by
    intro g h e; funext x; by_cases m : i ∈ x
    · have eq := congrFun (congrArg Prod.snd e) x; simpa [children,insert_eq_of_mem m] using eq
    · have eq := congrFun (congrArg Prod.fst e) x; simpa [children,erase_eq_of_notMem m] using eq
  have legal S (w : List I) : w ∈ Sᶜ.toList.permutations ↔ w.Nodup ∧ w.toFinset=Sᶜ := by
    rw [List.mem_permutations]; constructor
    · intro p
      exact ⟨p.nodup_iff.mpr (Finset.nodup_toList _),by ext x; simpa using (p.mem_iff (a:=x))⟩
    · rintro ⟨nd,eq⟩; apply (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).2; intro x
      simp only [mem_toList,←eq,List.mem_toFinset]
  have least S : IsLeast {b | ∃ w : List I,w.Nodup ∧ w.toFinset=Sᶜ ∧ bill f S w=b} (best S) := by
    let B := Sᶜ.toList.permutations.map (bill f S)
    have ne : B≠[] := by have h := (legal S Sᶜ.toList).2 ⟨Finset.nodup_toList _,by simp⟩
                         exact List.ne_nil_of_mem (List.mem_map_of_mem (f:=bill f S) h)
    obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp (show B.min?.isSome by simp [ne])
    have val : best S=b := by change B.min?.getD 0=b; rw [eq]; rfl
    obtain ⟨mem,min'⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨w,wm,wb⟩ := List.mem_map.mp mem; rw [val]
    refine ⟨⟨w,((legal S w).1 wm).1,((legal S w).1 wm).2,wb⟩,?_⟩
    rintro z ⟨v,nd,ve,rfl⟩; exact min' _ (List.mem_map_of_mem ((legal S v).2 ⟨nd,ve⟩))
  refine ⟨?_,?_,least,?_,?_⟩
  · intro S i; dsimp only [charge]; rw [filter_image,card_image_of_injective _ (inject i)]
  · intro S i im g gm; obtain ⟨v,_,rfl⟩ := mem_image.mp gm; constructor
    · apply mem_image.mpr; refine ⟨v.erase i,mem_univ _,?_⟩; funext x; apply congrArg f; ext j
      simp; grind
    · apply mem_image.mpr; refine ⟨insert i v,mem_univ _,?_⟩; funext x; apply congrArg f; ext j
      simp; grind
  · simp [best,bill]
  · intro S ne; apply le_antisymm
    · apply Finset.le_inf'; intro i m; obtain ⟨w,nd,eq,att⟩ := (least (insert i S)).1
      apply (least S).2; refine ⟨i::w,List.nodup_cons.mpr ⟨?_,nd⟩,?_,by rw [bill,att]⟩
      · intro im; have v := List.mem_toFinset.mpr im; rw [eq] at v; simp at v
      · simp [eq,show i ∉ S from mem_compl.mp m]
    · obtain ⟨w,nd,eq,att⟩ := (least S).1; cases w with
      | nil => exact (ne.ne_empty eq.symm).elim
      | cons i w =>
        have m : i ∈ Sᶜ := eq ▸ by simp
        have sub : w.toFinset=(insert i S)ᶜ := by
          rw [compl_insert,←eq,List.toFinset_cons,
            erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
        have le := (least (insert i S)).2 ⟨w,(List.nodup_cons.mp nd).2,sub,rfl⟩
        exact (Finset.inf'_le (fun i => charge f S i+best (insert i S)) m).trans
          (by rw [←att,bill]; omega)

end ResidualNodes
