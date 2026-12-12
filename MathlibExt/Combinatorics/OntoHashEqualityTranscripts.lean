/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-!
# Hash agreement tests conditioned on full occupancy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash families and finite address tables, pp. 64–67. Vadhan describes random hash
addresses for dictionary storage. The full-occupancy conditioning and group-equality counts are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OntoHashEqualityTranscripts

/-- **Number of full-occupancy tables.** Count the address tables on the given
finite types whose image contains every bucket, before imposing any equality tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash families and finite address tables, pp. 64–67. Vadhan describes finite tables
of hash addresses. Full occupancy is the conditioning event considered here. -/
noncomputable def onto (I B : Type*) := Nat.card {f : I → B // Function.Surjective f}

/-- **Equality transcripts and the last-key recurrence.** A surjective class map
specifies groups of keys whose addresses must agree. Among full-occupancy tables the
number passing all such equality tests is exactly the number of onto tables on the
classes. To count all onto tables with one additional labelled key, fix that key's
bucket: the remaining table either covers all buckets or covers all buckets except
that one and never uses it. Counts, rather than ratios, cover impossible occupancy
requests and empty key or address types without any conditioning on null events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash families and finite address tables, pp. 64–67. Vadhan uses finite random hash
assignments for dictionaries. The conditional transcript count and the full-occupancy recurrence
are proved here. -/
theorem transcript {I B C : Type*} [Finite I] [Fintype B] (q : I → C)
    (sur : Function.Surjective q) :
    Nat.card {f : I → B // Function.Surjective f ∧ ∀ i j,q i=q j → f i=f j}=onto C B ∧
      onto (Option I) B=Fintype.card B*onto I B + ∑ b : B,onto I {j // j≠b} := by
  classical
  let := Fintype.ofFinite I
  let X := {f : I → B // Function.Surjective f ∧ ∀ i j,q i=q j → f i=f j}
  let rep := fun c ↦ Classical.choose (sur c)
  have inv c : q (rep c)=c := Classical.choose_spec (sur c)
  let lift (f : X) : C → B := fun c ↦ f.val (rep c)
  have fac (f : X) i : lift f (q i)=f.val i := f.property.2 _ _ (inv _)
  let eq1 : X ≃ {f : C → B // Function.Surjective f} :=
    { toFun := fun f ↦ ⟨lift f,fun b ↦ by
        obtain ⟨i,hi⟩ := f.property.1 b; exact ⟨q i,(fac f i).trans hi⟩⟩
      invFun := fun f ↦ ⟨f.val ∘ q,f.property.comp sur,fun _ _ h ↦ congrArg f.val h⟩
      left_inv := fun f ↦ Subtype.ext (funext (fac f))
      right_inv := fun f ↦ Subtype.ext (funext (fun c ↦ congrArg f.val (inv c))) }
  refine ⟨Nat.card_congr eq1,?_⟩
  let all := {f : Option I → B // Function.Surjective f}
  let fiber := fun b : B ↦ {f : all // f.val none=b}
  let full := {g : I → B // Function.Surjective g}
  let omitB := fun b : B ↦ {g : I → {j : B // j≠b} // Function.Surjective g}
  have per (b : B) : Fintype.card (fiber b)=Fintype.card full+Fintype.card (omitB b) := by
    let erase (f : fiber b) : I → B := fun i ↦ f.val.val (some i)
    have rest (f : fiber b) y (ne : y≠b) : ∃ i,erase f i=y := by
      obtain ⟨k,h⟩ := f.val.property y; cases k with
      | none => exact False.elim (ne (h.symm.trans f.property))
      | some i => exact ⟨i,h⟩
    let add (g : I → B) (hg : ∀ y,y≠b → ∃ i,g i=y) : fiber b :=
      ⟨⟨fun k ↦ k.elim b g,fun y ↦ by
        by_cases h : y=b; · exact ⟨none,h.symm⟩
        obtain ⟨i,eq⟩ := hg y h; exact ⟨some i,eq⟩⟩,rfl⟩
    let build := fun z : full ⊕ omitB b ↦ match z with
      | .inl g => add g.val (fun y _ ↦ g.property y)
      | .inr g => add (fun i ↦ (g.val i).val) (fun y ne ↦ by
        obtain ⟨i,h⟩ := g.property ⟨y,ne⟩; exact ⟨i,congrArg Subtype.val h⟩)
    let pack (f : fiber b) : full ⊕ omitB b := if h : ∃ i,erase f i=b then
      .inl ⟨erase f,fun y ↦ by
        by_cases e : y=b; · exact e ▸ h
        exact rest f y e⟩ else
      .inr ⟨fun i ↦ ⟨erase f i,fun e ↦ h ⟨i,e⟩⟩,fun y ↦ by
        obtain ⟨i,hi⟩ := rest f y.val y.property; exact ⟨i,Subtype.ext hi⟩⟩
    let iso : fiber b ≃ full ⊕ omitB b :=
      { toFun := pack, invFun := build
        left_inv := by
          intro f; apply Subtype.ext; apply Subtype.ext; funext k; dsimp only [pack]; split_ifs <;>
            cases k <;> first | rfl | exact f.property.symm
        right_inv := by
          intro z; cases z with
          | inl g =>
            dsimp only [pack]
            rw [dite_eq_left (show ∃ i,erase (build (.inl g)) i=b from g.property b)]; rfl
          | inr g =>
            have no : ¬∃ i,erase (build (.inr g)) i=b := fun ⟨i,h⟩ ↦ (g.val i).property h
            dsimp only [pack]; rw [dite_eq_right no]; rfl }
    simpa using Fintype.card_congr iso
  have split := Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : all ↦ f.val none))
  change Nat.card all=_
  rw [← split,Nat.card_eq_fintype_card,Fintype.card_sigma]
  change (∑ b,Fintype.card (fiber b))=_
  simp_rw [per,Finset.sum_add_distrib]; simp [full,omitB,onto,Nat.card_eq_fintype_card]


end MathlibExt.Combinatorics.OntoHashEqualityTranscripts
