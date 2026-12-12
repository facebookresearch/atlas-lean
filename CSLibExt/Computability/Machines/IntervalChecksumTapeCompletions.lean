/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # What interval checksums determine about a finite tape -/

@[expose] public section
namespace TapeCheck

/-- **An interval read subtracts the two prefix totals at its cuts.**
The cuts run from zero through the tape length, inclusive. In increasing order this
is the additive checksum of the intervening cells; the reverse order negates it.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape cells. Defined here. -/
def checksum {A : Type*} [AddCommGroup A] {n : Nat} (x : Fin n → A) (i j : Fin (n + 1)) :=
  Fin.partialSum x j-Fin.partialSum x i

/-- **The component of a cut connects endpoints of all measured intervals without orientation.**
A cut untouched by the observations is a singleton component.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the tape model. Defined here. -/
abbrev Component {n : Nat} (read : Fin (n + 1) → Fin (n + 1) → Prop) :=
  Quotient (Relation.EqvGen.setoid read)

/-- **One freely chosen additive shift per unanchored component parametrizes all consistent tapes.**
Fix the interval observations of one reference tape over a finite nontrivial abelian
group $A$. With $c$ components of cuts, exactly $|A|^{c-1}$ tapes give those observations.
A further interval checksum is forced exactly when its endpoints are connected. The
empty tape, unconstrained cuts and disconnected observation graphs are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and symbols, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the addressed tape; additive checksums are defined here. Proved here. -/
theorem completions {A : Type*} [AddCommGroup A] [Fintype A] [Nontrivial A] {n : Nat}
    (read : Fin (n + 1) → Fin (n + 1) → Prop) (x : Fin n → A) :
    let C := Component read; let key : Fin (n + 1) → C := Quotient.mk _
    let fits := fun y : Fin n → A => ∀ i j,read i j → checksum y i j=checksum x i j
    let F := {y : Fin n → A // fits y}
    Nonempty (F ≃ ({c : C // c≠key 0} → A)) ∧ Nat.card F=(Fintype.card A)^(Nat.card C-1) ∧
    ∀ i j,(∀ y,fits y → checksum y i j=checksum x i j) ↔ key i=key j := by
  classical
  intro C key fits F
  let diff (y : Fin n → A) (i : Fin (n + 1)) := Fin.partialSum y i-Fin.partialSum x i
  have match' (y : Fin n → A) (i j : Fin (n + 1)) :
      checksum y i j=checksum x i j ↔ diff y i=diff y j := by
    dsimp [diff,checksum]; constructor <;> intro h <;> grind [sub_eq_sub_iff_add_eq_add,add_comm]
  have const' (y : F) (i j) (c : Relation.EqvGen read i j) : diff y.val i=diff y.val j := by
    induction c with
    | rel i j e => exact (match' ..).1 (y.property i j e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ig => exact ih.trans ig
  let offset (y : F) : C → A := Quotient.lift (diff y.val) (const' y)
  let ext0 (g : {c : C // c≠key 0} → A) (c : C) := if h : c=key 0 then 0 else g ⟨c,h⟩
  let pref (g : {c : C // c≠key 0} → A) (i : Fin (n + 1)) := Fin.partialSum x i+ext0 g (key i)
  let make (g : {c : C // c≠key 0} → A) (i : Fin n) := pref g i.succ-pref g i.castSucc
  have total (g) (i : Fin (n + 1)) : Fin.partialSum (make g) i=pref g i := by
    induction i using Fin.induction with
    | zero => simp [pref,ext0]
    | succ i ih => rw [Fin.partialSum_succ,ih]; dsimp only [make]; abel
  have profile (g) (i) : diff (make g) i=ext0 g (key i) := by
    dsimp only [diff]; rw [total]; simp [pref]
  have works (g) : fits (make g) := by
    intro i j e; apply (match' ..).2; rw [profile,profile]
    exact congrArg (ext0 g) (Quotient.sound (Relation.EqvGen.rel _ _ e))
  have off (y : F) (i) : offset y (key i)=diff y.val i := rfl
  have anchored (y : F) (c) : ext0 (fun v => offset y v.val) c=offset y c := by
    by_cases h : c=key 0; · subst c; simp [ext0,off,diff]
    simp [ext0,h]
  let e : F ≃ ({c : C // c≠key 0} → A) := {
    toFun := fun y c => offset y c.val
    invFun := fun g => ⟨make g,works g⟩
    left_inv := by intro y; apply Subtype.ext; funext i
                   simp only [make,pref,anchored,off,diff,Fin.partialSum_succ]; abel
    right_inv := by
      intro g; funext c; obtain ⟨v,h⟩ := c; induction v using Quotient.inductionOn with
      | _ i => change diff (make g) i=_; rw [profile]; exact dite_eq_right h }
  let _ : Fintype C := Fintype.ofFinite C
  have card := Nat.card_congr e
  refine ⟨⟨e⟩,?_,?_⟩
  · simpa [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_subtype_compl] using card
  · intro i j; constructor
    · intro forced; by_contra ne
      obtain ⟨b,nz⟩ := exists_ne (0 : A)
      let bump (v : {c : C // c≠key 0}) :=
        if v.val=key i ∨ (key i=key 0 ∧ v.val=key j) then b else 0
      have eq := (match' ..).1 (forced (make bump) (works _)); rw [profile,profile] at eq
      by_cases ai : key i=key 0 <;> by_cases aj : key j=key 0 <;> simp_all [ext0,bump]
    · intro eq y h; apply (match' ..).2
      exact (off ⟨y,h⟩ i).symm.trans ((congrArg (offset ⟨y,h⟩) eq).trans (off _ j))

end TapeCheck
