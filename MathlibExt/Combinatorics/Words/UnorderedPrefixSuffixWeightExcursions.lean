/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # The unoriented prefix-suffix weight fiber of a binary word -/

@[expose] public section
namespace EndWeights
open Finset

/-- **Read the two end weights after each inward step, forgetting which end gave which weight.**
The word is given as pairs of its outermost remaining bits, left and right. For an
odd length the middle bit is separate; the total weight and the end weights fix
that bit. The two incoming counts allow the scan to continue partway through.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed words. The paired end readout is local. Defined here. -/
def read (a b : Nat) : List (Bool × Bool) → List (Nat × Nat)
  | [] => []
  | (x,y)::w => let c := a+x.toNat; let d := b+y.toNat
                 (min c d,max c d)::read c d w

/-- **An orientation choice occurs on leaving a tied end weight with two different bits.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite word positions. The excursion counter is local. Defined here. -/
def leaves (a b : Nat) : List (Bool × Bool) → Nat
  | [] => 0 | (x,y)::w => (if a=b ∧ x≠y then 1 else 0)+leaves (a+x.toNat) (b+y.toNat) w

/-- **Generate the entire fiber by optional exchanges at tie-breaking steps.**
The returned pairs name the left and right ends. When a tie breaks, keeping the
reference orientation and swapping the entire remaining paired suffix are separate
choices. They are not separate choices at a step that preserves a tie.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered prefixes. The orientation generator is local. Defined here. -/
def family (a b : Nat) : List (Bool × Bool) → Finset (List (Bool × Bool))
  | [] => {[]}
  | (x,y)::w =>
    let F := (family (a+x.toNat) (b+y.toNat) w).image ((x,y)::·)
    if a=b ∧ x≠y then F ∪ F.image (List.map (fun p => p.swap)) else F

/-- **Every ambiguity exchanges the ends for a whole excursion, independently across meetings.**
From the same incoming weights, the named reference trajectory and every other
word with identical unordered readings can be generated as follows. Keep each
next pair, except that when a tie breaks the entire remaining scan may be exchanged.
Further independent exchanges are allowed after later ties. Distinct choices give
exactly two to the number of departures from equality, without double-counting
equal next bits or a final return to equality.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word prefixes and suffixes. The orientation-fiber characterization is local. Proved
here. -/
theorem excursions (a b : Nat) (w : List (Bool × Bool)) :
    (∀ z,z ∈ family a b w ↔ read a b z=read a b w) ∧
      (family a b w).card=2^leaves a b w := by
  let flip := List.map (fun p : Bool × Bool => p.swap)
  have twice z : flip (flip z)=z := by simp [flip,List.map_map,Function.comp_def]
  have mirror a b z : read b a (flip z)=read a b z := by
    induction z generalizing a b with
    | nil => rfl
    | cons v z ih => obtain ⟨x,y⟩ := v; simp only [flip,List.map_cons,Prod.swap,read]
                     rw [min_comm,max_comm]; congr 1; exact ih ..
  have local' (a b : Nat) (x y u v : Bool) :
      (min (a+u.toNat) (b+v.toNat)=min (a+x.toNat) (b+y.toNat) ∧
       max (a+u.toNat) (b+v.toNat)=max (a+x.toNat) (b+y.toNat)) →
      (u=x ∧ v=y) ∨ (a=b ∧ x≠y ∧ u=y ∧ v=x) := by
    cases x <;> cases y <;> cases u <;> cases v <;> simp <;> omega
  induction w generalizing a b with
  | nil => refine ⟨?_,by simp [family,leaves]⟩; intro z; cases z <;> simp [family,read]
  | cons p w ih =>
    obtain ⟨x,y⟩ := p; let S := family (a+x.toNat) (b+y.toNat) w
    obtain ⟨spec,count⟩ := ih (a+x.toNat) (b+y.toNat)
    change ∀ z,z ∈ S ↔ _ at spec; change S.card=_ at count
    let F := S.image ((x,y)::·); let G := F.image flip
    have size : F.card=S.card := card_image_of_injective _ List.cons_injective
    have gs : G.card=F.card := card_image_of_injective _ (fun _ _ h => by
      simpa only [twice] using congrArg flip h)
    have mem p z : p::z ∈ F ↔ p=(x,y) ∧ z ∈ S := by simp [F,and_comm,eq_comm]
    have alt p z : p::z ∈ G ↔ p=(y,x) ∧ flip z ∈ S := by
      constructor
      · intro m; obtain ⟨u,um,hu⟩ := mem_image.mp m; obtain ⟨v,vm,rfl⟩ := mem_image.mp um
        change (y,x)::flip v=p::z at hu; obtain ⟨eq,tr⟩ := List.cons.inj hu
        rw [←tr,twice]; exact ⟨eq.symm,vm⟩
      · rintro ⟨rfl,h⟩; exact mem_image.mpr ⟨(x,y)::flip z,(mem ..).2 ⟨rfl,h⟩,by
          simp [flip,List.map_map,Function.comp_def]⟩
    let add := a=b ∧ x≠y
    change (∀ z,z ∈ (if add then F ∪ G else F) ↔ _) ∧ (if add then F ∪ G else F).card=_
    refine ⟨?_,?_⟩
    · intro z; cases z with
      | nil => by_cases eq : add <;> simp [eq,F,G,flip,read]
      | cons p z => obtain ⟨u,v⟩ := p; constructor
                    · intro h; split_ifs at h with m
                      · rcases mem_union.mp h with h|h
                        · obtain ⟨eq,sz⟩ := (mem ..).1 h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
                          simp only [read,List.cons.injEq,true_and]; exact (spec _).1 sz
                        · obtain ⟨eq,sz⟩ := (alt ..).1 h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
                          obtain ⟨ab,_⟩ := m; subst b; have e := (spec _).1 sz
                          rw [mirror] at e; simp [read,min_comm,max_comm,e]
                      · obtain ⟨eq,sz⟩ := (mem ..).1 h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
                        simp [read,(spec _).1 sz]
                    · intro h; obtain ⟨head,tail⟩ := List.cons.inj h
                      rcases local' _ _ _ _ _ _ (Prod.mk.inj head) with ⟨rfl,rfl⟩|⟨ab,ne,rfl,rfl⟩
                      · have m := (mem _ z).2 ⟨rfl,(spec _).2 tail⟩
                        split_ifs; · exact mem_union_left _ m
                        exact m
                      · subst b; have m : add := ⟨rfl,ne⟩; simp only [m,ite_true,mem_union]; right
                        exact (alt ..).2 ⟨rfl,(spec _).2 (by rw [mirror]; exact tail)⟩
    · by_cases m : add
      · have dis : Disjoint F G := by
          apply disjoint_left.mpr; intro z f g; obtain ⟨v,_,rfl⟩ := mem_image.mp f
          exact m.2 (Prod.mk.inj ((alt ..).1 g).1).1
        have h : a=b ∧ x≠y := m
        rw [ite_eq_left m,card_union_of_disjoint dis,gs,size,count,leaves,ite_eq_left h,pow_add]
        ring
      · have h : ¬(a=b ∧ x≠y) := m; simp [m,leaves,h,size,count]

end EndWeights
