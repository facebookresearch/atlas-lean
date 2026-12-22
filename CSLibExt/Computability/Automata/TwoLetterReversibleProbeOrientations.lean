/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Anonymous observations of two reversible letter actions -/

@[expose] public section
namespace RevOrient

/-- **Two ordered pairs give the same anonymous observation if they agree up to exchange.**
Repeated entries give no evidence about the order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, state transitions indexed by a letter, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
letter-indexed successors. The anonymity is local. Defined here. -/
def Match {X : Type*} (a b c d : X) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

/-- **A probe tests two starting states under one common hidden letter.**
Individual rows and designated synchronous probes must match both possible outcomes
without identifying either letter by name. Both candidate letter maps must be bijective.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, state transitions indexed by a letter, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. The probes are local. Defined here. -/
def Fits {Q : Type*} (P R : Equiv.Perm Q) (probe : Q → Q → Prop) (f : Bool → Q → Q) :=
  (∀ b,Function.Bijective (f b)) ∧ (∀ i,Match (f false i) (f true i) (P i) (R i)) ∧
    ∀ i j,probe i j → Match (f false i,f false j) (f true i,f true j) (P i,P j) (R i,R j)

/-- **The number of ordered completions is two to the number of independent orientation classes.**
The state type `Q` is finite.
Only rows with two distinct successors have a choice. Join such a row $i$ to the row
whose first successor is the second successor of $i$, and join each synchronously
probed pair of distinct-successor rows. The quotient by these joins has one free
orientation bit per class. The bijection counts full tables, not just possible row masks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, state transitions indexed by a letter, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
state transitions. The orientation classification is local. Proved here. -/
theorem count {Q : Type*} [Finite Q] (P R : Equiv.Perm Q) (probe : Q → Q → Prop) :
    let D := {i // P i≠R i}; let step := fun i => P.symm (R i)
    let edge := fun i j : D => step i.val=j.val ∨ probe i.val j.val
    Nonempty ({f // Fits P R probe f} ≃ (Quot edge → Bool)) ∧
      Nat.card {f // Fits P R probe f}=2^(Nat.card (Quot edge)) := by
  classical
  intro D step edge
  let mask (v : Quot edge → Bool) (i : Q) := if h : P i≠R i then v (Quot.mk edge ⟨i,h⟩) else false
  let table (v : Quot edge → Bool) (b : Bool) (i : Q) := if b=mask v i then P i else R i
  have act (i) : P (step i)=R i := P.apply_symm_apply _
  have stepD (i) : P (step i)≠R (step i) ↔ P i≠R i := by
    rw [act]; constructor <;> intro ne eq
    · have si : step i=i := P.injective ((act i).trans eq.symm); exact ne (congrArg R si.symm)
    · have si : i=step i := R.injective eq; exact ne ((congrArg P si).trans (act i))
  have bit (v i) : mask v (step i)=mask v i := by
    by_cases h : P i=R i
    · have s : step i=i := P.injective ((act i).trans h.symm); rw [s]
    · simp only [mask,dite_eq_left h,dite_eq_left ((stepD i).2 h)]
      exact congrArg v (Quot.sound (r:=edge) (Or.inl rfl : edge ⟨i,h⟩ ⟨step i,(stepD i).2 h⟩)).symm
  have legal (v) : Fits P R probe (table v) := by
    refine ⟨?_,?_,?_⟩
    · intro b
      suffices inj : Function.Injective (table v b) from ⟨inj,Finite.surjective_of_injective inj⟩
      intro i j eq; dsimp only [table] at eq; split_ifs at eq with h k k
      · exact P.injective eq
      · have s : i=step j := P.injective (eq.trans (act j).symm); rw [s,bit] at h; contradiction
      · have s : step i=j := P.injective ((act i).trans eq); rw [←s,bit] at k; contradiction
      · exact R.injective eq
    · intro i; cases e : mask v i <;> simp [table,e,Match]
    · intro i j ij; by_cases a : P i=R i <;> by_cases b : P j=R j
      all_goals try (cases u : mask v i <;> cases t : mask v j <;> simp [table,u,t,Match,a,b]; done)
      have e : mask v i=mask v j := by
        simp only [mask,dite_eq_left a,dite_eq_left b]
        exact congrArg v (Quot.sound (r:=edge) (Or.inr ij : edge ⟨i,a⟩ ⟨j,b⟩))
      cases h : mask v j <;> simp [table,e,h,Match]
  let send (v : Quot edge → Bool) : {f // Fits P R probe f} := ⟨table v,legal v⟩
  have bij : Function.Bijective send := by
    constructor
    · intro v w e; funext c; induction c using Quot.inductionOn with | _ i =>
        have z := congrFun (congrFun (congrArg Subtype.val e) false) i.val
        have ne := i.property; cases a : v (Quot.mk edge i) <;> cases b : w (Quot.mk edge i) <;>
          simp_all [send,table,mask]
    · rintro ⟨f,valid⟩; let swap (i : Q) := decide (f false i≠P i)
      have row (i b) : f b i=if b=swap i then P i else R i := by
        obtain same|other := valid.2.1 i <;> cases b <;> simp_all [swap]
      have constant (i j : D) (link : edge i j) : swap i=swap j := by
        by_contra diff
        have a := i.property; have b := j.property
        rcases link with s|ij
        · have e : P j.val=R i.val := s ▸ act i.val
          have collision (c : Bool) (z : f c i.val=f c j.val) : False :=
            diff (congrArg swap ((valid.1 c).injective z))
          change swap i.val≠swap j.val at diff
          cases l : swap i.val <;> cases r : swap j.val
          · exact diff (l.trans r.symm)
          · exact collision true (by rw [row i.val,row j.val,l,r]; simpa using e.symm)
          · exact collision false (by rw [row i.val,row j.val,l,r]; simpa using e.symm)
          · exact diff (l.trans r.symm)
        · change swap i.val≠swap j.val at diff
          have pair := valid.2.2 i j ij
          cases l : swap i.val <;> cases r : swap j.val <;>
            simp_all [Match,row i.val,row j.val]
      let v := Quot.lift (fun i : D => swap i.val) constant
      refine ⟨v,Subtype.ext ?_⟩; funext b i; change table v b i=f b i; rw [row i b]
      by_cases ne : P i=R i <;> simp [table,mask,ne,v]
  let e := (Equiv.ofBijective send bij).symm
  exact ⟨⟨e⟩,by rw [Nat.card_congr e,Nat.card_fun]; simp⟩

end RevOrient
