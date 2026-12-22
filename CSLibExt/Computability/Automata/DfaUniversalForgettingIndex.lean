/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Universal state forgetting by fixed-length words -/

@[expose] public section
namespace ForgetIndex

/-- **Two starting states coalesce at a horizon if every word of that length merges them.**
No final-state observation is used, and the same word acts on both starts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic runs. This fixed-clock equivalence is local. Defined here. -/
def layer {A Q : Type*} (M : DFA A Q) (k : Nat) : Setoid Q where
  r p q := ∀ w : List A,w.length=k → M.evalFrom p w=M.evalFrom q w
  iseqv := ⟨fun _ _ _ => rfl,fun h w e => (h w e).symm,fun h g w e => (h w e).trans (g w e)⟩

/-- **A stable layer never changes again, and the universal reset horizon is at most $n-1$.**
Class counts decrease strictly before stabilization. A machine on $n$ states that
forgets its start at any fixed horizon already does so at length $n-1$. In contrast
to finding a reset word, the requirement is on every word at the indicated length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The uniform horizon criterion is local. Proved here. -/
theorem bound {A Q : Type*} [Fintype Q] (M : DFA A Q) :
    let L := fun k => (layer M k).r; let c := fun k => Nat.card (Quotient (layer M k))
    (∀ k,c (k+1) ≤ c k) ∧
    (∀ k,c (k+1)=c k ↔ ∀ j p q,L (k+j) p q ↔ L k p q) ∧
    ((∃ k,∀ p q,L k p q) ↔ ∀ p q,L (Fintype.card Q-1) p q) := by
  classical
  intro L c
  have next (k p q) : L (k+1) p q ↔ ∀ a,L k (M.step p a) (M.step q a) := by
    constructor
    · intro h a w len; exact h (a::w) (by simp [len])
    · intro h w len; cases w with
      | nil => simp at len
      | cons a w => exact h a w (by simpa using len)
  have grow (k p q) : L k p q → L (k+1) p q := by
    induction k generalizing p q with
    | zero => intro h; have eq : p=q := h [] rfl; subst q; exact fun _ _ => rfl
    | succ k ih => intro h; exact (next ..).2 (fun a => ih _ _ ((next ..).1 h a))
  let collapse (k) : Quotient (layer M k) → Quotient (layer M (k+1)) :=
    Quotient.lift (Quotient.mk _) (fun _ _ h => Quotient.sound (grow k _ _ h))
  have onto (k) : Function.Surjective (collapse k) := by
    intro v; induction v using Quotient.inductionOn with | _ x => exact ⟨Quotient.mk _ x,rfl⟩
  have dec (k) : c (k+1) ≤ c k := by
    simpa only [c,Nat.card_eq_fintype_card] using
      Fintype.card_le_of_surjective (collapse k) (onto k)
  have eqs (k) : c (k+1)=c k ↔ ∀ p q,L (k+1) p q ↔ L k p q := by
    have bi := Fintype.bijective_iff_surjective_and_card (collapse k)
    constructor
    · intro e
      have eq : Fintype.card (Quotient (layer M k))=Fintype.card (Quotient (layer M (k+1))) := by
               simpa only [c,Nat.card_eq_fintype_card] using e.symm
      have inj := (bi.2 ⟨onto k,eq⟩).1; intro p q; refine ⟨?_,grow k p q⟩; intro h
      exact Quotient.exact (inj (show collapse k (Quotient.mk _ p)=collapse k (Quotient.mk _ q)
        from Quotient.sound h))
    · intro h; have inj : Function.Injective (collapse k) := by
        intro x y; induction x using Quotient.inductionOn with | _ p =>
          induction y using Quotient.inductionOn with | _ q =>
            exact fun e => Quotient.sound ((h p q).1 (Quotient.exact e))
      simpa only [c,Nat.card_eq_fintype_card] using (bi.1 ⟨inj,onto k⟩).2.symm
  have permanent (k) (eq : c (k+1)=c k) (j p q) : L (k+j) p q ↔ L k p q := by
    induction j generalizing p q with
    | zero => rfl
    | succ j ih => rw [Nat.add_succ,next]; simp only [ih]
                   exact (next ..).symm.trans ((eqs k).1 eq p q)
  refine ⟨dec,fun k => ⟨permanent k,fun h => (eqs k).2 (h 1)⟩,?_,fun h => ⟨_,h⟩⟩
  rintro ⟨t,all'⟩ p q
  let N := Fintype.card Q; let K := N-1
  have up {a b} (u : a ≤ b) {p q} (h : L a p q) : L b p q := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    induction d with | zero => exact h | succ d ih => exact grow _ _ _ (ih (by omega))
  by_cases early : t ≤ K; · exact up early (all' p q)
  have npos : 0 < N := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have cpos k : 0 < c k := by
    simp only [c,Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ M.start⟩
  have c0 : c 0 ≤ N := by
    simpa [c,N,Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective
      (Quotient.mk (layer M 0)) Quotient.mk_surjective
  by_cases plateau : ∃ i < K,c (i+1)=c i
  · obtain ⟨i,ik,e⟩ := plateau
    have h := (permanent i e (t-i) p q).1 (by
      simpa [Nat.add_sub_of_le (by omega : i ≤ t)] using all' p q)
    exact up ik.le h
  · have drop (j) (le : j ≤ K) : c j+j ≤ N := by
      induction j with
      | zero => simpa using c0
      | succ j ih => have bound := ih (by omega); have d := dec j
                     have ne : c (j+1)≠c j := fun e => plateau ⟨_,by omega,e⟩; omega
    have singleton : Fintype.card (Quotient (layer M K))=1 := by
      have b := drop K le_rfl; have pos := cpos K
      have eq : c K=1 := by dsimp only [K] at b pos ⊢; omega
      simpa only [c,Nat.card_eq_fintype_card] using eq
    obtain ⟨v,only⟩ := Fintype.card_eq_one_iff.mp singleton
    exact Quotient.exact ((only (Quotient.mk _ p)).trans (only (Quotient.mk _ q)).symm)

end ForgetIndex
