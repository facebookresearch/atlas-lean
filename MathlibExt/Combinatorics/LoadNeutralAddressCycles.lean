/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Load-neutral cycles in a two-address dictionary

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses dictionary writes and
collisions. The alternate-address protocol and the cycle witness for a marked key are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LoadNeutralAddressCycles
open Equiv Equiv.Perm Finset
variable {I B : Type*} [Fintype I] [DecidableEq I] [DecidableEq B]

/-- **Bucket count for an address table.** Count how many keys point to one specified
bucket. The comparison of directories below keeps every such count fixed, not just their sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan describes dictionary writes and
collisions. This per-address count is defined here. -/
def occupancy (a : I → B) (b : B) := (univ.filter (fun i ↦ a i=b)).card

/-- **One cycle suffices for a marked load-neutral switch.** Each of finitely many
keys has a home and a distinct alternate. A proposed switch set leaves all bucket counts
unchanged exactly when a permutation with that support sends every switched key to a key
whose home is its alternate. For a marked key, an allowed menu and a size budget, feasibility
is unchanged if the witnessing permutation must be a single cycle. No assumption of one key
per bucket, or of distinct alternatives across different keys, is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses dictionary addresses and
collisions. The alternate-address switch model and its exact cycle certificate are proved here.
-/
theorem switches (a b : I → B) (different : ∀ i, b i ≠ a i) (key : I) (menu : Finset I) (k : ℕ) :
    let target := fun (S : Finset I) i ↦ if i∈S then b i else a i
    let good := fun S ↦ ∀ v,occupancy (target S) v=occupancy a v
    let links := fun (σ : Perm I) ↦ ∀ i ∈ σ.support,a (σ i)=b i
    (∀ S,good S ↔ ∃ σ : Perm I,σ.support=S ∧ links σ) ∧
      ((∃ S,key∈S ∧ S⊆menu ∧ S.card≤k ∧ good S) ↔
        ∃ σ : Perm I,σ.IsCycle ∧ key∈σ.support ∧ σ.support⊆menu ∧ σ.support.card≤k ∧ links σ) := by
  classical
  intro target good links
  have counted (f : I → B) v : occupancy f v=∑ i,if f i=v then 1 else 0 := by
    simp [occupancy]
  have char S : good S ↔ ∃ σ : Perm I,σ.support=S ∧ links σ := by
    constructor
    · intro ok; let alt := fun i : S ↦ b i.val; let home := fun i : S ↦ a i.val
      have fibre v : Fintype.card {i : S // alt i=v}=Fintype.card {i : S // home i=v} := by
        let t := fun (f : I → B) (i : I) ↦ if f i=v then 1 else (0:ℕ)
        have eq : (∑ i,t (target S) i)=∑ i,t a i :=
          (counted _ _).symm.trans ((ok v).trans (counted _ _))
        have inside : (∑ i ∈ S,t (target S) i)=∑ i ∈ S,t b i := by
          apply sum_congr rfl; intro i hi; simp [t,target,hi]
        have out : (∑ i ∈ Sᶜ,t (target S) i)=∑ i ∈ Sᶜ,t a i := by
          apply sum_congr rfl; intro i hi; simp [t,target,mem_compl.mp hi]
        rw [← sum_add_sum_compl S,← sum_add_sum_compl S (t a),inside,out] at eq
        have sub := Nat.add_right_cancel eq
        have convS (g : I → ℕ) : (∑ i : S,g i)=∑ i ∈ S,g i := sum_attach S g
        rw [← convS (t b),← convS (t a)] at sub
        simpa [t,Fintype.card_subtype,alt,home] using sub
      let e v := Fintype.equivOfCardEq (fibre v); let τ : Perm S := Equiv.ofFiberEquiv e
      let σ : Perm I := ofSubtype τ
      have edge i (hi : i∈S) : a (σ i)=b i := by
        rw [show σ i=(τ ⟨i,hi⟩).val from ofSubtype_apply_of_mem τ hi]
        exact Equiv.ofFiberEquiv_map e ⟨i,hi⟩
      have support : σ.support=S := by
        ext i; rw [mem_support]; constructor
        · intro ne; by_contra out; exact ne (ofSubtype_apply_of_not_mem τ out)
        · intro inside fixed; have e := edge i inside; rw [fixed] at e; exact different i e.symm
      exact ⟨σ,support,fun i h ↦ edge i (support ▸ h)⟩
    · rintro ⟨σ,rfl,h⟩ v; have rel i : target σ.support i=a (σ i) := by
        dsimp [target]; by_cases hi : i∈σ.support; · simp [hi,h i hi]
        simp [hi,notMem_support.mp hi]
      rw [counted,counted]; simp_rw [rel]; exact Equiv.sum_comp σ (fun i ↦ if a i=v then 1 else 0)
  refine ⟨char,?_⟩; constructor
  · rintro ⟨S,atKey,allow,under,h⟩; obtain ⟨σ,sup,edge⟩ := (char S).mp h
    have hk : key∈σ.support := sup ▸ atKey; let τ := σ.cycleOf key
    have sub : τ.support⊆σ.support := support_cycleOf_le σ key
    refine ⟨τ,isCycle_cycleOf σ (mem_support.mp hk),mem_support.mpr ?_,sub.trans (sup ▸ allow),
      (card_le_card sub).trans (sup ▸ under),?_⟩
    · rwa [cycleOf_apply_self,← mem_support]
    · intro i hi; have sc := (mem_support_cycleOf_iff.mp hi).1
      change a ((σ.cycleOf key) i)=_; rw [sc.cycleOf_apply]; exact edge i (sub hi)
  · rintro ⟨σ,_,atKey,allow,under,h⟩; exact ⟨_,atKey,allow,under,(char _).mpr ⟨σ,rfl,h⟩⟩

end MathlibExt.Combinatorics.LoadNeutralAddressCycles
