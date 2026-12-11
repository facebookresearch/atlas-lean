/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Fibers of positionwise nullable-symbol deletion -/

@[expose] public section
namespace RuleDeletion

/-- **Generate one rewritten body per legal set of deleted positions.**
A true flag marks an occurrence eligible for deletion. Keep and delete are different
recipes even if the final symbol lists happen to coincide. The flags are supplied, not
computed by a nullability algorithm.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, removal of empty productions, pp. 16–17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source treats
each nullable occurrence as independently keepable or droppable. -/
def recipes {A : Type*} : List (A × Bool) → List (List A)
  | [] => [[]]
  | (a,f)::s => (if f then recipes s else []) ++ (recipes s).map (a::·)

/-- **Count just the deletion recipes that produce a specified output.**
Keeping a position requires consuming its matching target head; deleting an eligible
position keeps the target unchanged. This computes a fiber rather than counting the set
of distinct rewritten rules.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, removal of empty productions, pp. 16–17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This counts
collisions in the source's keep/drop construction. -/
def ways {A : Type*} [DecidableEq A] : List (A × Bool) → List A → Nat
  | [],t => if t=[] then 1 else 0
  | (a,f)::s,t => (if f then ways s t else 0) +
      match t with | [] => 0 | b::u => if b=a then ways s u else 0

/-- **Sum products of two counts across all ordered splits of the target.**
The initial summand uses an empty left output. With a nonempty target the remaining splits
put the first target letter on the left and split the remaining suffix. Empty right output
is therefore counted too.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, removal of empty productions, pp. 16–17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the split
sum associated to concatenating independently rewritten bodies. -/
def cuts {A : Type*} (f g : List A → Nat) : List A → Nat
  | [] => f []*g [] | a::t => f []*g (a::t)+cuts (fun u => f (a::u)) g t

/-- **Fiber multiplicities agree with explicit recipes and compose by a split sum.**
For any two flagged bodies, including adjacent repeated labels, count every recipe on
the concatenation by its unique cut between the two produced fragments. This counts
deletions of positions, not distinct parse trees in the grammar after normalization.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.9, removal of empty productions, pp. 16–17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
generates alternative productions. The multiplicity and arbitrary-body composition identity
here retain every recipe. -/
theorem compose {A : Type*} [DecidableEq A] (l r : List (A × Bool)) (t : List A) :
    ways l t=(recipes l).count t ∧ ways (l++r) t=cuts (ways l) (ways r) t := by
  have tally (s : List (A × Bool)) (v : List A) : ways s v=(recipes s).count v := by
    induction s generalizing v with
    | nil => cases v <;> simp [ways,recipes]
    | cons p s ih =>
      obtain ⟨a,b⟩ := p
      have nils : ((recipes s).map (a::·)).count []=0 := List.count_eq_zero_of_not_mem (by simp)
      cases b <;> cases v with
      | nil => simp [ways,recipes,ih,nils]
      | cons c v =>
        by_cases eq : c=a
        · subst c; simp [ways,recipes,List.count_map_of_injective _ _ List.cons_injective,ih]
        · have no : c::v ∉ (recipes s).map (a::·) := by simp [Ne.symm eq]
          simp [ways,recipes,eq,ih,List.count_eq_zero_of_not_mem no]
  have add (f g h : List A → Nat) (v : List A) : cuts (fun x => f x+g x) h v=
      cuts f h v+cuts g h v := by
    induction v generalizing f g with
    | nil => simp [cuts,Nat.add_mul]
    | cons a v ih => simp only [cuts,Nat.add_mul]; rw [ih]; omega
  have zero (g : List A → Nat) (v : List A) : cuts (fun _ => 0) g v=0 := by
    induction v <;> simp_all [cuts]
  let shift (a : A) (f : List A → Nat) (v : List A) := match v with
    | [] => 0 | b::u => if b=a then f u else 0
  have shiftLaw (a : A) (f g : List A → Nat) (v : List A) : cuts (shift a f) g v=
      shift a (cuts f g) v := by cases v with
    | nil => simp [cuts,shift]
    | cons b v => by_cases e : b=a <;> simp [cuts,shift,e,zero]
  have unit (v : List A) : cuts (ways ([] : List (A × Bool))) (ways r) v=ways r v := by
    cases v <;> simp [ways,cuts,zero]
  refine ⟨tally ..,?_⟩; induction l generalizing t with
  | nil => simp [unit]
  | cons p l ih => obtain ⟨a,b⟩ := p
                   cases b <;> simp only [List.cons_append]
                   · simp only [ways,Bool.false_eq_true,ite_false,Nat.zero_add]
                     change shift a (ways (l++r)) t=cuts (shift a (ways l)) (ways r) t
                     rw [shiftLaw]; exact congrFun (congrArg (shift a) (funext ih)) t
                   · change ways (l++r) t+shift a (ways (l++r)) t=_
                     change _=cuts (fun x => ways l x+shift a (ways l) x) (ways r) t
                     rw [add,shiftLaw,ih]
                     exact congrArg (_+·) (congrFun (congrArg (shift a) (funext ih)) t)

end RuleDeletion
