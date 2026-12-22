/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic

namespace InformationTheory.Refractory

/-- Distinct boundaries closer than the refractory interval. -/
@[expose] public def near (L i j : ℕ) : Prop := i ≠ j ∧ i < j+L ∧ j < i+L

/-- A noise phase may change only at permitted boundaries and never twice too close together. -/
@[expose] public def legal (L : ℕ) (permit : ℕ → Prop) (p : ℕ → Bool) : Prop :=
  (∀ i, p i ≠ p (i+1) → permit i) ∧
    ∀ i j, near L i j → p i ≠ p (i+1) → p j = p (j+1)

/-- The relative phase of the two input tapes changes at this boundary. -/
public abbrev active (x y : ℕ → Bool) (i : ℕ) : Prop :=
  (x i ^^ y i) ≠ (x (i+1) ^^ y (i+1))

/-- Two disagreement changes too close for either private phase to carry both. -/
@[expose] public def link (L : ℕ) (x y : ℕ → Bool) (i j : ℕ) : Prop :=
  active x y i ∧ active x y j ∧ near L i j

/-- `Walk E o i b` holds when there is a walk from `o` to `i`, each step going from `u` to `v`
with `E u v`, whose number of steps is odd exactly when `b = true`; the empty walk gives
`Walk E o o false`. -/
public inductive Walk (E : ℕ → ℕ → Prop) (o : ℕ) : ℕ → Bool → Prop
  | start : Walk E o o false
  | hop {i j b} : Walk E o i b → E i j → Walk E o j (!b)

/-- `admits x y A B i b` says: if the relative bit `x ⊕ y` changes at boundary `i`
(`active x y i`), then the phase that `b` designates may flip at `i`, that is `A i` (the first
tape's permission) holds when `b = true` and `B i` holds when `b = false`. -/
@[expose] public def admits (x y : ℕ → Bool) (A B : ℕ → Prop) (i : ℕ) (b : Bool) :=
  active x y i → if b then A i else B i

/-- The two additive binary observations coincide under separate legal phase sequences. -/
@[expose] public def common (L : ℕ) (x y : ℕ → Bool) (A B : ℕ → Prop) : Prop :=
  ∃ p q, legal L A p ∧ legal L B q ∧ ∀ i, (x i ^^ p i) = (y i ^^ q i)

private theorem flip {a b c d u v t w : Bool} (h : (a ^^ u) = (b ^^ t))
    (h' : (c ^^ v) = (d ^^ w)) (hd : (a ^^ b) ≠ (c ^^ d)) : (t ≠ w ↔ u=v) := by
  revert h h' hd
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> cases t <;> cases w <;>
    decide

private def phase (c : ℕ → Bool) (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => if active x y n ∧ c n=true then !(phase c x y n) else phase c x y n

private theorem color (L : ℕ) (x y : ℕ → Bool) (A B : ℕ → Prop) : common L x y A B ↔
    ∃ c : ℕ → Bool, (∀ i, admits x y A B i (c i)) ∧ ∀ i j, link L x y i j → c i ≠ c j := by
  constructor
  · rintro ⟨p,q,hp,hq,eq⟩
    let c := fun i => decide (p i ≠ p (i+1))
    refine ⟨c,?_,?_⟩
    · intro i hi
      by_cases h : p i=p (i+1)
      · simpa [c,h] using hq.1 i ((flip (eq i) (eq (i+1)) hi).2 h)
      · simpa [c,h] using hp.1 i h
    intro i j ⟨hi,hj,hij⟩ e
    by_cases h : p i=p (i+1)
    · have k : p j=p (j+1) := by simpa [c,h] using e
      exact ((flip (eq j) (eq (j+1)) hj).2 k) (hq.2 i j hij ((flip (eq i) (eq (i+1)) hi).2 h))
    · have k : p j ≠ p (j+1) := by simpa [c,h] using e
      exact k (hp.2 i j hij h)
  · rintro ⟨c,ha,hc⟩
    let p := phase c x y
    let q := fun i => (x i ^^ y i) ^^ p i
    have hp (i : ℕ) : p i ≠ p (i+1) ↔ active x y i ∧ c i=true := by
      change p i ≠ (if active x y i ∧ c i = true then !(p i) else p i) ↔ _
      split_ifs with h <;> simp [h]
    have hq (i : ℕ) : q i ≠ q (i+1) ↔ active x y i ∧ c i=false := by
      by_cases hd : active x y i
      · have eq' (a) : (x a ^^ p a) = (y a ^^ q a) := by
          dsimp [q]; cases x a <;> cases y a <;> cases p a <;> decide
        rw [flip (eq' i) (eq' (i+1)) hd]
        have e := hp i
        cases z : c i with
        | false =>
          have he : p i = p (i+1) := by by_contra h; simpa [z] using (e.mp h).2
          simp [he, hd]
        | true =>
          have he := e.mpr ⟨hd,z⟩
          simp [he]
      · have he : p i=p (i+1) := by by_contra h; exact hd ((hp i).mp h).1
        have hh : (x i ^^ y i)=(x (i+1) ^^ y (i+1)) := not_ne_iff.mp hd
        have hs : q i = q (i+1) := congrArg₂ Bool.xor hh he
        simp [hs,hd]
    refine ⟨p,q,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro i hi; obtain ⟨hd,ht⟩ := (hp i).1 hi; simpa [ht] using ha i hd
    · intro i j hn hi; by_contra hj
      obtain ⟨di,ci⟩ := (hp i).1 hi; obtain ⟨dj,cj⟩ := (hp j).1 hj
      exact hc i j ⟨di,dj,hn⟩ (ci.trans cj.symm)
    · intro i hi; obtain ⟨hd,ht⟩ := (hq i).1 hi; simpa [ht] using ha i hd
    · intro i j hn hi; by_contra hj
      obtain ⟨di,ci⟩ := (hq i).1 hi; obtain ⟨dj,cj⟩ := (hq j).1 hj
      exact hc i j ⟨di,dj,hn⟩ (ci.trans cj.symm)
    · intro i; dsimp [q]; cases x i <;> cases y i <;> cases p i <;> decide

private theorem paths (E : ℕ → ℕ → Prop) (sym : ∀ i j, E i j → E j i)
    (A : ℕ → Bool → Prop) : (∃ c : ℕ → Bool,
    (∀ i, A i (c i)) ∧ ∀ i j, E i j → c i ≠ c j) ↔
    (∀ a i, ¬(Walk E a i false ∧ Walk E a i true)) ∧
    ∀ a, ¬((∃ i b, Walk E a i b ∧ ¬A i b) ∧ (∃ j q, Walk E a j q ∧ ¬A j (!q))) := by
  classical
  constructor
  · rintro ⟨c,ha,hc⟩
    have code {a i b} (h : Walk E a i b) : c i = (c a ^^ b) := by
      induction h with
      | start => simp
      | @hop i j b _ h ih =>
        have hne := hc i j h
        revert ih hne; cases c i <;> cases c j <;> cases c a <;> cases b <;> decide
    constructor
    · rintro a i ⟨u,v⟩; have he := (code u).symm.trans (code v); revert he; cases c a <;> decide
    · rintro a ⟨⟨i,b,p,hu⟩,⟨j,q,r,hv⟩⟩
      cases h : c a with
      | false => exact hu (by simpa [code p,h] using ha i)
      | true => exact hv (by simpa [code r,h] using ha j)
  · rintro ⟨unique,ok⟩
    let connected := fun i a => ∃ b, Walk E a i b
    have anyRoot (i : ℕ) : ∃ a, connected i a := ⟨i,false,.start⟩
    let root := fun i => Nat.find (anyRoot i)
    have eqRoot {i j} (e : E i j) : root i = root j := by
      apply Nat.le_antisymm
      · obtain ⟨b,h⟩ := Nat.find_spec (anyRoot j)
        exact Nat.find_min' (anyRoot i) ⟨!b,h.hop (sym i j e)⟩
      · obtain ⟨b,h⟩ := Nat.find_spec (anyRoot i)
        exact Nat.find_min' (anyRoot j) ⟨!b,h.hop e⟩
    have pick (a : ℕ) : ∃ v : Bool, ∀ i b, Walk E a i b → A i (v ^^ b) := by
      by_cases bad : ∃ i b, Walk E a i b ∧ ¬A i b
      · refine ⟨true,?_⟩; intro i b w; by_contra nh
        exact ok a ⟨bad,i,b,w,by simpa using nh⟩
      · refine ⟨false,?_⟩; intro i b w; by_contra nh
        exact bad ⟨i,b,w,by simpa using nh⟩
    choose v hv using pick
    have par (i) : ∃ b, Walk E (root i) i b := Nat.find_spec (anyRoot i)
    choose bit hw using par
    refine ⟨fun i => v (root i) ^^ bit i,fun i => hv _ _ _ (hw i),?_⟩
    intro i j e; have r := eqRoot e
    have t : Walk E (root j) j (!(bit i)) := r ▸ (hw i).hop e
    have b : bit j = !(bit i) := by
      have p := hw j
      have det {x y : Bool} (hx : Walk E (root j) j x) (hy : Walk E (root j) j y) : x=y := by
        cases x <;> cases y <;> try rfl
        · exact (unique _ _ ⟨hx,hy⟩).elim
        · exact (unique _ _ ⟨hy,hx⟩).elim
      exact det p t
    change (v (root i) ^^ bit i) ≠ (v (root j) ^^ bit j)
    rw [r,b]; cases v (root j) <;> cases bit i <;> decide


end InformationTheory.Refractory

namespace InformationTheory
open Refractory

/-- **Parity walks decide when two tapes can produce one report under refractory flips.**
Two infinite binary tapes may each acquire an unknown initial polarity and then change that
polarity at privately permitted boundaries. Two changes of the same polarity process must be
at least $L$ ticks apart. Link distinct boundaries closer than $L$ where the relative bit of the
input tapes changes. A common observed tape exists precisely under two conditions. From no anchor
can walks of both parities end at one boundary. And at every anchor at least one orientation of
walk parity respects all private permissions: there cannot be both a forbidden assignment under
direct parity and another under reversed parity. True assigns a change to the first tape.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, Exercise IV.12, p. 464, for binary additive noise with memory. Proved here:
the compatibility test for privately restricted changes with a refractory gap.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem private_refractory_phase_confusion (L : ℕ) (x y : ℕ → Bool) (A B : ℕ → Prop) :
    common L x y A B ↔
      (∀ a i, ¬(Walk (link L x y) a i false ∧ Walk (link L x y) a i true)) ∧
      ∀ a, ¬((∃ i b, Walk (link L x y) a i b ∧ ¬admits x y A B i b) ∧
        (∃ j q, Walk (link L x y) a j q ∧ ¬admits x y A B j (!q))) := by
  apply (color L x y A B).trans
  apply paths
  rintro i j ⟨hi,hj,hn,d,e⟩
  exact ⟨hj,hi,hn.symm,e,d⟩

end InformationTheory
