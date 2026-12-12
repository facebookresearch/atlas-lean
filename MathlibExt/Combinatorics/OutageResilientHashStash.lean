/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
# Flexible hash placement after slot outages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan considers injective placement in a hash table.
The multiple-choice, shared-stash model with adversarial failed slots is analyzed here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OutageResilientHashStash
open Finset
variable {I B : Type*} [Finite I] [DecidableEq B]

/-- **Placement after a slot outage.** Each key receives either a surviving regular
slot from its candidate set or one of $s$ overflow slots. All assignments are injective,
including the overflow part. A placement may depend on the observed failed slots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan discusses injectivity in static hashing. The
shared overflow slots and alternative regular addresses are added here. -/
def places (A : I → Finset B) (F : Finset B) (s : ℕ) :=
  ∃ g : I → B ⊕ Fin s,Function.Injective g ∧ ∀ i,match g i with
    | .inl b => b ∈ A i ∧ b ∉ F
    | .inr _ => True

/-- **Sharp stash threshold under bounded slot failure.** Give each of finitely many
keys its own finite menu of regular slots. A common stash of $s$ slots suffices after
every outage of at most $d$ regular slots if and only if every key subset has size at
most $s$ plus its neighborhood size less $d$, floored at zero before adding $s$. The
same criterion for one fixed outage counts only surviving neighbors. No randomized
hash-family hypothesis is needed and the reassignments need not agree across outages.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hash tables, pp. 66–67. Vadhan requires collision-free storage on the keys of
interest. The contingent matching criterion with a stash and arbitrary outages is proved here. -/
theorem threshold (A : I → Finset B) (s d : ℕ) :
    (∀ F,places A F s ↔ ∀ X : Finset I,X.card≤((X.biUnion A) \ F).card+s) ∧
      ((∀ F : Finset B,F.card≤d → places A F s) ↔
        ∀ X : Finset I,X.card≤((X.biUnion A).card-d)+s) := by
  classical
  have fixed (F : Finset B) : places A F s ↔ ∀ X : Finset I,X.card≤((X.biUnion A) \ F).card+s := by
    let T := fun i ↦ (A i \ F).disjSum (univ : Finset (Fin s))
    have valid (g : I → B ⊕ Fin s) (i : I) : g i ∈ T i ↔ match g i with
      | .inl b => b ∈ A i ∧ b ∉ F
      | .inr _ => True := by cases g i <;> simp [T]
    have same (X : Finset I) (ne : X.Nonempty) : X.biUnion T=((X.biUnion A) \ F).disjSum univ := by
      ext z; cases z with
      | inl b => simp [T]; aesop
      | inr k => simpa [T] using (show ∃ i,i ∈ X from ne)
    have hall := all_card_le_biUnion_card_iff_existsInjective' T
    constructor
    · rintro ⟨g,inj,allowed⟩ X; rcases X.eq_empty_or_nonempty with rfl|ne
      · simp
      have bd := hall.mpr ⟨g,inj,fun i ↦ (valid g i).mpr (allowed i)⟩ X
      simpa [same X ne] using bd
    · intro bound; obtain ⟨g,inj,ok⟩ := hall.mp (fun X ↦ by
        rcases X.eq_empty_or_nonempty with rfl|ne; · simp
        simpa [same X ne] using bound X)
      exact ⟨g,inj,fun i ↦ (valid g i).mp (ok i)⟩
  refine ⟨fixed,⟨?_,?_⟩⟩
  · intro all X; let N := X.biUnion A
    obtain ⟨F,sub,size⟩ := exists_subset_card_eq (s := N) (min_le_left N.card d)
    have bd := (fixed F).mp (all F (size.trans_le (min_le_right ..))) X
    change X.card≤(N \ F).card+s at bd; rw [card_sdiff_of_subset sub,size] at bd
    change X.card≤(N.card-d)+s; omega
  · intro bound F size; apply (fixed F).mpr; intro X; have b := bound X
    have h := card_sdiff_add_card_inter (X.biUnion A) F
    have le := card_le_card (inter_subset_right (s₁ := X.biUnion A) (s₂ := F)); omega

end MathlibExt.Combinatorics.OutageResilientHashStash
