/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Leaf-split and cherry-collapse distance on ordered binary shapes -/

@[expose] public section
namespace ForkEdit
open Finset

/-- **A shape stores its internal addresses, closed under taking prefixes.**
Boolean directions distinguish the two ordered children. Each missing child of an
internal address is a leaf; the empty address set denotes a one-leaf shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parse shapes. Defined here. -/
abbrev Shape := {S : Finset (List Bool) // ∀ p ∈ S,∀ q,q <+: p → q ∈ S}

/-- **A split expands one leaf to an internal fork, leaving every other address alone.**
Both endpoints are shapes, so the added address cannot have a missing ancestor.
Reversing a split contracts a fork whose children are leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. Defined here. -/
def Split (a b : Shape) := ∃ p ∉ a.val,b.val=insert p a.val

/-- **A script performs exactly the indicated number of selected splits or collapses.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the binary shape setting. Defined here. -/
inductive Script : Nat → Shape → Shape → Prop where
  | stop (s) : Script 0 s s
  | next {k s t u} : (Split s t ∨ Split t s) → Script k t u → Script (k+1) s u

/-- **The shortest edit count is the internal-address symmetric difference.**
For any two finite ordered shapes, their common internal addresses form another shape.
One shortest route contracts only forks absent from the target down to that intersection,
then expands only the forks still needed. The singleton-leaf shape needs no separate
nonemptiness assumption. An edit changes a single address, never a whole subtree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered full binary parse shapes. Proved here. -/
theorem metric (a b : Shape) :
    let d := fun x y : Shape => (x.val \ y.val).card+(y.val \ x.val).card
    IsLeast {k | Script k a b} (d a b) ∧ ∃ c : Shape,c.val=a.val ∩ b.val ∧
      Relation.ReflTransGen Split c a ∧ Relation.ReflTransGen Split c b ∧
      Script (a.val \ b.val).card a c ∧ Script (b.val \ a.val).card c b := by
  classical
  intro d
  have append' {i j : Nat} {s t u : Shape} (h : Script i s t) (g : Script j t u) :
      Script (i+j) s u := by
    induction h with
    | stop => simpa using g
    | next e _ ih => simpa [Nat.succ_add] using Script.next e (ih g)
  have expand (n) (x y : Shape) (sub : x.val ⊆ y.val) (e : (y.val \ x.val).card=n) :
      Relation.ReflTransGen Split x y ∧ Script n x y ∧ Script n y x := by
    induction n using Nat.strong_induction_on generalizing x with | ind n ih =>
      by_cases same : x.val=y.val
      · have xy := Subtype.ext same; subst x; have z : n=0 := by simpa using e.symm
        rw [z]; exact ⟨.refl,.stop _,.stop _⟩
      have ne : (y.val \ x.val).Nonempty :=
        sdiff_nonempty.mpr (fun bad => same (Subset.antisymm sub bad))
      obtain ⟨p,pm,short⟩ := exists_min_image _ List.length ne; obtain ⟨py,px⟩ := mem_sdiff.mp pm
      have isShape : ∀ v ∈ insert p x.val,∀ q,q <+: v → q ∈ insert p x.val := by
        intro v vm q pre; rcases mem_insert.mp vm with rfl|vx
        · by_cases eq : q=v; · simp [eq]
          apply mem_insert_of_mem; by_contra no; have qm := mem_sdiff.mpr ⟨y.property v py q pre,no⟩
          have lb := short q qm; exact eq (pre.eq_of_length_le lb)
        · exact mem_insert_of_mem (x.property v vx q pre)
      let z : Shape := ⟨insert p x.val,isShape⟩; have st : Split x z := ⟨p,px,rfl⟩
      have sy : z.val ⊆ y.val := insert_subset py sub
      have setEq : y.val \ z.val=(y.val \ x.val).erase p := by ext v; simp [z]; tauto
      have sz : (y.val \ z.val).card+1=n := by
        rw [setEq,card_erase_of_mem pm]; have := card_pos.mpr ne; omega
      obtain ⟨path,fw,bw⟩ := ih _ (by omega) z sy rfl
      refine ⟨Relation.ReflTransGen.head st path,sz ▸ Script.next (Or.inl st) fw,?_⟩
      have tail : Script 1 z x := .next (Or.inr st) (.stop x); exact sz ▸ append' bw tail
  have delta {x y : Shape} (h : Split x y) (t : Shape) : d x t≤d y t+1 ∧ d y t≤d x t+1 := by
    obtain ⟨p,px,e⟩ := h; dsimp only [d]; rw [e]
    have right : t.val \ insert p x.val=(t.val \ x.val).erase p := by ext i; simp; tauto
    rw [right]; by_cases pt : p ∈ t.val
    · have left : insert p x.val \ t.val=x.val \ t.val := by ext; simp; grind
      rw [left,card_erase_of_mem (mem_sdiff.mpr ⟨pt,px⟩)]; omega
    · have left : insert p x.val \ t.val=insert p (x.val \ t.val) := by ext; simp; grind
      have m : p ∉ x.val \ t.val := fun h => px (mem_sdiff.mp h).1
      have h : p ∉ t.val \ x.val := fun h => pt (mem_sdiff.mp h).1
      rw [left,card_insert_of_notMem m,erase_eq_of_notMem h]; omega
  have lower {n s t} (h : Script n s t) : d s t≤n := by
    induction h with
    | stop => simp [d]
    | @next k s t u st _ ih => rcases st with e|e
                               · have := (delta e u).1; omega
                               · have := (delta e u).2; omega
  let c : Shape := ⟨a.val ∩ b.val,fun p pm q h => mem_inter.mpr
    ⟨a.property _ (mem_inter.mp pm).1 _ h,b.property _ (mem_inter.mp pm).2 _ h⟩⟩
  obtain ⟨ca,_,ac'⟩ := expand _ c a inter_subset_left rfl
  obtain ⟨cb,cb',_⟩ := expand _ c b inter_subset_right rfl
  have aa : a.val \ c.val=a.val \ b.val := by ext; simp [c]
  have bb : b.val \ c.val=b.val \ a.val := by ext; simp [c]
  rw [aa] at ac'; rw [bb] at cb'
  exact ⟨⟨append' ac' cb',fun _ h => lower h⟩,c,rfl,ca,cb,ac',cb'⟩

end ForkEdit
