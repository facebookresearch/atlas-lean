/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Common triple-probe answers of two hidden pairings -/

@[expose] public section
namespace PairingPanels
open Finset Relation
variable {I : Type*}

/-- **A pairing sends every name to a different mate and returns after a second application.**
Mate identities are not returned by the probe. The two ends of a pair refer to one and the
same relationship, and a name cannot be paired with itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named input queries.
The pairing model is local. Defined here. -/
def pairing (r : I → I) := Function.Involutive r ∧ ∀ i, r i ≠ i

/-- **A panel returns one bit indicating the presence of some entire pair.**
The set contains named sites, and the measurement is positive when it contains both a name
and its mate. The main experiment uses sets of three distinct sites and does not say which
two sites are matched on a positive reading.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies deterministic
probes. The triple containment read is local. Defined here. -/
def hit (r : I → I) (T : Finset I) := ∃ x ∈ T, r x ∈ T

private theorem edgeSupport [Fintype I] (n : 8 ≤ Fintype.card I) (a b p : I → I)
    (ha : pairing a) (hb : pairing b) (hp : pairing p)
    (agree : ∀ T : Finset I, T.card = 3 → (hit a T ↔ hit b T) → (hit p T ↔ hit a T)) :
    ∀ i, p i = a i ∨ p i = b i := by
  classical
  intro i; by_contra! bad; let j:=p i; have ij : i ≠ j := (hp.2 i).symm
  let U : Finset I := {i,j,a i,a j,b i,b j}
  have size : U.card ≤ 6 := by
    have q1:=card_insert_le i ({j,a i,a j,b i,b j} : Finset I)
    have q2:=card_insert_le j ({a i,a j,b i,b j} : Finset I)
    have q3:=card_insert_le (a i) ({a j,b i,b j} : Finset I)
    have q4:=card_insert_le (a j) ({b i,b j} : Finset I)
    have q5:=card_insert_le (b i) ({b j} : Finset I)
    simp only [card_singleton] at q5; dsimp only [U]; omega
  obtain ⟨k,_,away⟩:=exists_mem_notMem_of_card_lt_card (s:=U) (t:=univ)
    (by simpa using size.trans_lt (by omega : 6 < Fintype.card I))
  have clean : k ≠ i ∧ k ≠ j ∧ k ≠ a i ∧ k ≠ a j ∧ k ≠ b i ∧ k ≠ b j := by simpa [U] using away
  let T : Finset I := {i,j,k}; have ct : T.card = 3 := by simp [T,ij,clean.1.symm,clean.2.1.symm]
  have absent (r : I → I) (h : pairing r) (wrong : j ≠ r i) (x : k ≠ r i) (y : k ≠ r j) :
      ¬hit r T := by
    have back : r j ≠ i := fun e => wrong ((h.1 j).symm.trans (congrArg r e))
    have noI : r k ≠ i := fun e => x ((h.1 k).symm.trans (congrArg r e))
    have noJ : r k ≠ j := fun e => y ((h.1 k).symm.trans (congrArg r e))
    rintro ⟨v,hv,hr⟩; simp only [T,mem_insert,mem_singleton] at hv hr
    rcases hv with rfl|rfl|rfl <;> first | exact hr.elim (h.2 _) (fun u => u.elim wrong.symm x.symm)
                                          | exact hr.elim back (fun u => u.elim (h.2 _) y.symm)
                                          | exact hr.elim noI (fun u => u.elim noJ (h.2 _))
  have na:=absent a ha bad.1 clean.2.2.1 clean.2.2.2.1
  have nb:=absent b hb bad.2 clean.2.2.2.2.1 clean.2.2.2.2.2
  exact na ((agree T ct (iff_of_false na nb)).mp ⟨i,by simp [T],by simp [T,j]⟩)

private theorem selected (a b : I → I) (ha : pairing a) (hb : pairing b) (f : I → Bool)
    (stable : ∀ i, f (a i) = f i ∧ f (b i) = f i) :
    let p:=fun i => if f i then b i else a i
    pairing p ∧ ∀ T : Finset I, T.card = 3 → (hit a T ↔ hit b T) → (hit p T ↔ hit a T) := by
  classical
  intro p; have inv : pairing p := by
    constructor <;> intro i <;> cases z:f i <;>
      simp [p,z,(stable i).1,(stable i).2,ha.1 i,hb.1 i,ha.2 i,hb.2 i]
  refine ⟨inv,?_⟩; intro T size common; constructor
  · rintro ⟨i,mem,pm⟩; cases z:f i
    · exact ⟨i,mem,by simpa [p,z] using pm⟩
    · exact common.mpr ⟨i,mem,by simpa [p,z] using pm⟩
  · intro yes; obtain ⟨i,ii,ai⟩:=yes; obtain ⟨j,jj,bj⟩:=common.mp ⟨i,ii,ai⟩
    let L : Finset I := {i,a i}; let R : Finset I := {j,b j}
    have meet : ¬Disjoint L R := by
      intro nope; have sub : L ∪ R ⊆ T := by
        intro x hx; simp only [L,R,mem_union,mem_insert,mem_singleton] at hx; grind
      have le:=card_le_card sub; rw [card_union_of_disjoint nope] at le
      have l : L.card = 2 := by simp [L,(ha.2 i).symm]
      have r : R.card = 2 := by simp [R,(hb.2 j).symm]
      omega
    obtain ⟨x,l,r⟩:=not_disjoint_iff.mp meet
    have left : x ∈ T ∧ a x ∈ T := by
      rcases mem_insert.mp l with rfl|h
      · exact ⟨ii,ai⟩
      · obtain rfl:=mem_singleton.mp h; exact ⟨ai,by rw [ha.1 i]; exact ii⟩
    have right : x ∈ T ∧ b x ∈ T := by
      rcases mem_insert.mp r with rfl|h
      · exact ⟨jj,bj⟩
      · obtain rfl:=mem_singleton.mp h; exact ⟨bj,by rw [hb.1 j]; exact jj⟩
    exact ⟨x,left.1,by cases z:f x <;> simp [p,z,left.2,right.2]⟩

/-- **Shared triple answers leave precisely independent switches on alternating components.**
On a finite roster with at least eight names, take two fixed-point-free pairings. A proposed
mate table is a pairing with exactly their shared answers on every triple where they agree
if and only if it takes the first or second pairing according to a bit per name, constant
along every pair edge of both references. This permits independent choices in different
alternating components, with no observable choice on a common pair. There is no observation
on the triples where the two references differ.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named probes. The
common-answer fiber is local. Proved here. -/
theorem fiber [Fintype I] (n : 8 ≤ Fintype.card I) (a b p : I → I) (ha : pairing a)
    (hb : pairing b) :
    (pairing p ∧ ∀ T : Finset I, T.card = 3 → (hit a T ↔ hit b T) → (hit p T ↔ hit a T)) ↔
      ∃ f : I → Bool, (∀ i, f (a i) = f i ∧ f (b i) = f i) ∧
        ∀ i, p i = if f i then b i else a i := by
  classical
  constructor
  · rintro ⟨hp,read⟩; have support:=edgeSupport n a b p ha hb hp read
    let f:=fun i => decide (p i ≠ a i)
    have paired (r : I → I) (hr : pairing r) (i : I) : p (r i) = r (r i) ↔ p i = r i := by
      rw [hr.1 i]; exact ⟨fun e => ((hp.1 (r i)).symm.trans (congrArg p e)).symm,
        fun e => e ▸ hp.1 i⟩
    refine ⟨f,?_,?_⟩
    · intro i; constructor
      · exact decide_eq_decide.mpr (not_congr (paired a ha i))
      · by_cases eq : a i = b i; · rw [←eq]; exact decide_eq_decide.mpr (not_congr (paired a ha i))
        have back : a (b i) ≠ b (b i) := by
          rw [hb.1 i]; intro e; exact eq ((ha.1 (b i)).symm.trans (congrArg a e)).symm
        apply decide_eq_decide.mpr; have x:=support i; have y:=support (b i)
        have z:=paired b hb i; grind
    · intro i; by_cases e : p i = a i
      · simp [f,e]
      · rw [ite_eq_left (show f i = true from decide_eq_true e)]
        exact (support i).resolve_left e
  · rintro ⟨f,stable,eq⟩; obtain rfl:=funext eq; exact selected a b ha hb f stable

/-- **One alternating component suffices to witness ambiguity on any retained triple menu.**
Two genuinely different pairings fit the same answers on a menu of three-name subsets of a
finite roster. Prescribe any name where the mates differ. There is a rival matching the
reference outside the alternating component of this name, taking the second pairing on that
whole component, and preserving every retained answer. In particular the necessary erasures
for this rival are a subset of those for the supplied rival, with no assumption on prices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
single-component witness is local. Proved here. -/
theorem isolate (a b : I → I) (ha : pairing a) (hb : pairing b) (x : I) (diff : a x ≠ b x)
    (M : Finset I → Prop) (menu : ∀ T, M T → T.card = 3 ∧ (hit a T ↔ hit b T)) :
    let connected := ReflTransGen (fun i j => j = a i ∨ j = b i) x
    ∃ p, pairing p ∧ p x ≠ a x ∧ (∀ i, (connected i → p i = b i) ∧ (¬connected i → p i = a i)) ∧
      ∀ T, M T → (hit p T ↔ hit a T) := by
  classical
  intro connected; let f:=fun i => decide (connected i)
  have cap {i j} (e : j = a i ∨ j = b i) (back : i = a j ∨ i = b j) : f j = f i :=
    decide_eq_decide.mpr ⟨fun h => h.tail back,fun h => h.tail e⟩
  have stable i : f (a i) = f i ∧ f (b i) = f i :=
    ⟨cap (Or.inl rfl) (Or.inl (ha.1 i).symm),cap (Or.inr rfl) (Or.inr (hb.1 i).symm)⟩
  have ok:=selected a b ha hb f stable
  refine ⟨_,ok.1,?_,?_,fun T h => ok.2 T (menu T h).1 (menu T h).2⟩
  · simp [f,connected,ReflTransGen.refl,Ne.symm diff]
  · intro i; constructor <;> intro h <;> simp [f,h]


/-- **An incomplete triple panel can force a choice between two everywhere different pairings.**
For every $k$ of at least four, take two names in each of $k$ blocks. There are two pairings
which differ at every name and are the only pairings realizing all their common triple answers.
Hence the number of names that must change together in a rival on some retained panel has no
absolute bound. The roster is fixed before the triple answers are read.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named probes. The
long all-or-nothing pairing ambiguity is local. Proved here. -/
theorem long (k : ℕ) (many : 4 ≤ k) :
    ∃ a b : Fin k × Bool → Fin k × Bool, pairing a ∧ pairing b ∧ (∀ i, a i ≠ b i) ∧
      ∀ p, pairing p → (∀ T : Finset (Fin k × Bool), T.card = 3 → (hit a T ↔ hit b T) →
        (hit p T ↔ hit a T)) → p = a ∨ p = b := by
  classical
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let h:=finRotate (n + 1)
  let a:=fun x : Fin (n + 1) × Bool => (x.1,!x.2)
  let b : Fin (n + 1) × Bool → Fin (n + 1) × Bool
    | (i,false) => (h.symm i,true)
    | (i,true) => (h i,false)
  have ha : pairing a := by constructor <;> rintro ⟨i,s⟩ <;> cases s <;> simp [a]
  have hb : pairing b := by constructor <;> rintro ⟨i,s⟩ <;> cases s <;> simp [b]
  have away (i : Fin (n + 1)) : h i ≠ i := by
    intro eq; have v:=congrArg Fin.val eq; change ((finRotate _) i).val = i.val at v
    rw [coe_finRotate] at v; split_ifs at v with last
    · subst i; simp only [Fin.val_last] at v; omega
    · omega
  have diff : ∀ x, a x ≠ b x := by
    rintro ⟨i,s⟩ e; cases s
    · have eq : i = h.symm i := congrArg Prod.fst e
      exact away i (by simpa only [Equiv.apply_symm_apply] using congrArg h eq)
    · exact away i (congrArg Prod.fst e).symm
  refine ⟨a,b,ha,hb,diff,?_⟩; intro p hp read
  have pop : 8 ≤ Fintype.card (Fin (n + 1) × Bool) := by simp; omega
  obtain ⟨f,stable,mix⟩:=(fiber pop a b p ha hb).mp ⟨hp,read⟩
  have eq i : f (i,true) = f (i,false) := (stable (i,false)).1
  have advance i : f (h i,false) = f (i,false) := ((stable (i,true)).2).trans (eq i)
  have flat (i : Fin (n + 1)) : f (i,false) = f (0,false) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have step:=advance j.castSucc
      have rot : h j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [rot] at step; exact step.trans ih
  have same (x : Fin (n + 1) × Bool) : f x = f (0,false) := by
    obtain ⟨i,s⟩:=x; cases s; · exact flat i
    exact (eq i).trans (flat i)
  cases branch:f (0,false)
  · left; funext i; simpa only [same i,branch,Bool.false_eq_true,↓reduceIte] using mix i
  · right; funext i; simpa only [same i,branch,↓reduceIte] using mix i

end PairingPanels
