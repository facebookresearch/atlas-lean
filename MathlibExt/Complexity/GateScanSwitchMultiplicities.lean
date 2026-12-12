/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Reordering test batches and counting adjacent gate verdict changes -/

@[expose] public section
namespace GateScan

/-- **The pattern inventory enumerates possible gate verdict words for two class sizes.**
An order places each of the $a$ false and $b$ true test cases once. The auxiliary budget
bounds the number of symbols; take it to be $a+b$ for complete scans.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit values, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines Boolean circuit
outputs. Defined here. -/
def patterns : Nat → Nat → Nat → List (List Bool)
  | 0,a,b => if a+b=0 then [[]] else []
  | n+1,a,b => (if a=0 then [] else (patterns n (a-1) b).map (false::·))++
      (if b=0 then [] else (patterns n a (b-1)).map (true::·))

/-- **A switch is a change from one actual verdict to the next.**
No edge is charged before the first verdict when the preceding value is absent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit values, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean gate
values. Defined here. -/
def changes : Option Bool → List Bool → Nat
  | _,[] => 0 | p,b::s => (if p=some (!b) then 1 else 0)+changes (some b) s

/-- **A scan is reconstructed by drawing the next case from the indicated verdict class.**
The two streams may have different types. Their left and right tags record the fixed
gate verdict. Successful completion consumes both streams entirely.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit values, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines gate outputs on
inputs. Defined here. -/
def merge {A B : Type*} : List Bool → List A → List B → Option (List (A ⊕ B))
  | [],[],[] => some [] | [],_,_ => none
  | false::s,a::l,r => (merge s l r).map (Sum.inl a::·) | false::_,[],_ => none
  | true::s,l,b::r => (merge s l r).map (Sum.inr b::·) | true::_,_,[] => none

/-- **Scan multiplicities factor into verdict patterns and independent within-class orders.**
For distinct named cases within each class, a concrete scan has precisely one successful
encoding: its verdict word and the two projected case orders. For each admissible word,
every permutation of each class gives a distinct scan. The number at switch count $k$
is the pattern count times the two factorials, including the empty batch.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit values, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies Boolean evaluation
at each input. Proved here. -/
theorem distribution {A B : Type*} (l : List A) (r : List B)
    (hl : l.Nodup) (hr : r.Nodup) (k : Nat) :
    let W := (patterns (l.length+r.length) l.length r.length).filter (fun s => changes none s=k)
    let codes := W ×ˢ (l.permutations ×ˢ r.permutations)
    let scans := codes.filterMap (fun (s,a,b) => merge s a b)
    scans.Nodup ∧ scans.length=W.length*l.length.factorial*r.length.factorial ∧
      ∀ t,t ∈ scans ↔ (t.filterMap Sum.getLeft?).Perm l ∧ (t.filterMap Sum.getRight?).Perm r ∧
        changes none (t.map Sum.isRight)=k := by
  classical
  intro W codes scans
  have spec (s : List Bool) (a : List A) (b : List B) (t : List (A ⊕ B)) :
      merge s a b=some t ↔ t.map Sum.isRight=s ∧ t.filterMap Sum.getLeft?=a ∧
        t.filterMap Sum.getRight?=b := by
    induction s generalizing a b t with
    | nil => cases a <;> cases b <;> cases t <;> simp [merge]
    | cons c s ih =>
      cases t with
      | nil => cases c <;> cases a <;> cases b <;> simp [merge]
      | cons h t =>
        cases c <;> cases a <;> cases b <;> cases h <;> simp [merge,Option.map_eq_some_iff,ih]
        all_goals grind
  have words (n a b : Nat) : (patterns n a b).Nodup ∧ ∀ w,w ∈ patterns n a b ↔
      w.length=n ∧ w.count false=a ∧ w.count true=b := by
    induction n generalizing a b with
    | zero => by_cases z : a+b=0 <;> simp [patterns,z] <;> grind
    | succ n ih =>
      have L := ih (a-1) b; have R := ih a (b-1); constructor
      · simp only [patterns,List.nodup_append]; split_ifs <;> simp_all [List.nodup_map_iff]; grind
      · intro w; cases w with
        | nil => simp [patterns]
        | cons c w => cases c <;> simp only [patterns,List.mem_append,List.length_cons]
                      all_goals split_ifs <;> simp_all <;> omega
  have lengthOK (s : List Bool) (a : List A) (b : List B) (ha : s.count false=a.length)
      (hb : s.count true=b.length) : (merge s a b).isSome := by
    induction s generalizing a b with
    | nil => cases a <;> cases b <;> simp_all [merge]
    | cons c s ih => cases c <;> cases a <;> cases b <;> simp_all [merge]
  let dec := fun (p : List Bool × List A × List B) => merge p.1 p.2.1 p.2.2
  have ok (p) (h : p ∈ codes) : (dec p).isSome := by
    obtain ⟨w,a,b⟩ := p; obtain ⟨wm,ab⟩ := List.mem_product.mp h
    obtain ⟨am,bm⟩ := List.mem_product.mp ab
    have m := (words _ _ _).2 w |>.mp (List.mem_filter.mp wm).1
    exact lengthOK _ _ _ (m.2.1.trans (List.mem_permutations.mp am).length_eq.symm)
      (m.2.2.trans (List.mem_permutations.mp bm).length_eq.symm)
  have unique (p q) (t : List (A ⊕ B)) (hp : dec p=some t) (hq : dec q=some t) : p=q := by
    obtain ⟨s,a,b⟩ := p; obtain ⟨z,c,d⟩ := q; have u := (spec s a b t).1 hp
    have v := (spec z c d t).1 hq; grind
  have nd : codes.Nodup := (List.Nodup.product ((words _ _ _).1.filter _) <|
    (List.nodup_permutations l hl).product (List.nodup_permutations r hr))
  have pack (z : List (List Bool × List A × List B)) (h : z.Nodup) (all : ∀ p ∈ z,(dec p).isSome) :
      (z.filterMap dec).Nodup ∧ (z.filterMap dec).length=z.length := by
    induction z with
    | nil => simp
    | cons p z ih =>
      have pos := all p (by simp); obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp pos
      obtain ⟨no,tail⟩ := List.nodup_cons.mp h
      obtain ⟨nd,sz⟩ := ih tail (fun q m => all q (by simp [m]))
      simp only [List.filterMap_cons,e,List.nodup_cons,List.length_cons,sz]
      refine ⟨⟨?_,nd⟩,True.intro⟩; intro mem; obtain ⟨q,m,eq⟩ := List.mem_filterMap.mp mem
      exact no (unique _ _ _ e eq ▸ m)
  obtain ⟨nodup,len⟩ := pack codes nd ok
  refine ⟨nodup,?_,?_⟩
  · simpa [codes,List.length_product,List.length_permutations,Nat.mul_assoc] using len
  intro t; simp only [scans,codes,List.mem_filterMap,List.mem_product,Prod.exists,
    List.mem_permutations]
  constructor
  · rintro ⟨w,a,b,⟨wm,am,bm⟩,e⟩; obtain ⟨ew,ea,eb⟩ := (spec _ _ _ _).1 e
    exact ⟨ea ▸ am,eb ▸ bm,ew ▸ of_decide_eq_true (List.mem_filter.mp wm).2⟩
  · rintro ⟨am,bm,chg⟩; let w := t.map Sum.isRight
    have cnt (z : List (A ⊕ B)) :
        (z.map Sum.isRight).count false=(z.filterMap Sum.getLeft?).length ∧
        (z.map Sum.isRight).count true=(z.filterMap Sum.getRight?).length := by
      induction z with
      | nil => simp
      | cons h t ih => cases h <;> simp_all [List.filterMap_cons,Sum.getLeft?,Sum.getRight?]
    have all (z : List Bool) : z.length=z.count false+z.count true := by
      induction z with | nil => simp | cons b s ih => cases b <;> simp [List.length_cons] <;> omega
    have m := cnt t; have wl := all w; change w.count false=_ ∧ w.count true=_ at m
    refine ⟨w,_,_,⟨List.mem_filter.mpr ⟨((words _ _ _).2 w).2 ?_,decide_eq_true chg⟩,am,bm⟩,
      (spec _ _ _ _).2 ⟨rfl,rfl,rfl⟩⟩; have a := am.length_eq; have b := bm.length_eq; omega

end GateScan
