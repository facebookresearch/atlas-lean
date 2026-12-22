/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Information erased by an addressed tape-write trace -/

@[expose] public section
namespace TapeBackup

/-- **A fixed trace acts on each tape by overwriting its listed addresses in order.**
Each write carries its value independently of the old tape. The address type need not be
finite; the write trace always is. Later writes take precedence at repeated addresses.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape updates, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tape writes. Proved here. -/
def applyWrites {I A : Type*} [DecidableEq I] (w : List (I × A)) (t : I → A) : I → A :=
  w.foldl (fun s p => Function.update s p.1 p.2) t

/-- **The touched set contains the distinct addresses receiving any write.**
Repeated writes, including writes of the same value, count as one touched cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape updates, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tape writes. Proved here. -/
def touched {I A : Type*} [DecidableEq I] (w : List (I × A)) := (w.map Prod.fst).toFinset

/-- **The observable information after a write trace is exactly the original untouched tape.**
The alphabet is assumed finite with at least two symbols, for the whole statement. Then two initial
tapes give the same final tape exactly when they agree at every untouched address. The final tape
together with a snapshot of a set of original cells determines the initial tape exactly when the
snapshot contains every touched address. If the alphabet has $q$ symbols, each attained final tape
has $q^k$ antecedents, where $k$ is the number of touched addresses. Addresses may still range over
an infinite type.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape updates, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tape writes. Proved here. -/
theorem fibers {I A : Type*} [DecidableEq I] [Fintype A] [Nontrivial A] (w : List (I × A))
    (t : I → A) (S : Set I) :
    let W := touched w
    (∀ u v, applyWrites w u=applyWrites w v ↔ ∀ i ∉ W, u i=v i) ∧
    (Function.Injective (fun u : I → A => (applyWrites w u,fun i : S => u i)) ↔ ↑W ⊆ S) ∧
    Nat.card {u : I → A // applyWrites w u=applyWrites w t}=Fintype.card A^W.card := by
  classical
  have law (ops : List (I × A)) (u v : I → A) : applyWrites ops u=applyWrites ops v ↔
      ∀ i ∉ touched ops, u i=v i := by
    induction ops generalizing u v with
    | nil => simpa [applyWrites,touched] using (show u=v ↔ ∀ i, u i=v i from ⟨congrFun,funext⟩)
    | cons p ops ih =>
      change applyWrites ops (Function.update u p.1 p.2)=
        applyWrites ops (Function.update v p.1 p.2) ↔ _
      rw [ih]; simp only [touched,List.mem_toFinset,List.mem_map,Prod.exists,exists_and_right,
        exists_eq_right,not_exists,Function.update_apply,List.map_cons,List.toFinset_cons,
        Finset.mem_insert,not_or,and_imp]; constructor <;> intro h i <;> grind
  intro W; refine ⟨law w,?_,?_⟩
  · constructor
    · intro inj i mem; by_contra no
      obtain ⟨a,b,ne⟩ := exists_pair_ne A; let u := fun _ : I => a; let v := Function.update u i b
      have same : applyWrites w u=applyWrites w v := (law ..).2 (by
        intro j hj; have out : j≠i := by rintro rfl; exact hj mem
        simp [v,out])
      have snap : (fun j : S => u j)=(fun j : S => v j) := by
        funext j; have e : j.val≠i := by rintro eq; exact no (eq ▸ j.property)
        simp [v,e]
      have eq := congrFun (inj (Prod.ext same snap)) i; exact ne (by simpa [v,u] using eq)
    · intro sub u v eq; obtain ⟨final,snap⟩ := Prod.mk.inj eq; funext i; by_cases mem : i ∈ W
      · exact congrFun snap ⟨i,sub mem⟩
      · exact (law ..).1 final i mem
  · let equiv : {u : I → A // applyWrites w u=applyWrites w t} ≃ (W → A) := {
      toFun := fun u i => u.val i
      invFun := fun f => ⟨fun i => if h : i ∈ W then f ⟨i,h⟩ else t i,
        (law ..).2 (by intro i hi; simp [show i ∉ W from hi])⟩
      left_inv := by intro u; apply Subtype.ext; funext i; by_cases e : i ∈ W
                     · simp [e]
                     · simpa [e] using ((law ..).1 u.property i e).symm
      right_inv := by intro f; funext i; simp [i.property] }
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card]; simp

end TapeBackup
