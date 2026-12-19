/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# What subset collision probabilities identify in random tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan uses random
hash functions and discusses dictionary collisions. The exact marginal readout and the four-key
ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RandomDirectoryFiberMarginals
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq B]

/-- **Whole fiber at a marked key.** These are all keys mapped to the same address
as the marked one in the specified table. The numeric address itself is not reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan describes
dictionary addresses and collisions. This marked fiber is used here. -/
def fiber (h : I → B) (i : I) := univ.filter (fun j ↦ h j=h i)

private theorem zeta [DecidableEq I] {K : Type*} [Fintype K] (F : K → Finset I) (w : K → ℝ)
    (A : Finset I) :
      (∑ k,if A⊆F k then w k else 0)=
        ∑ Z : Finset I,if A⊆Z then (∑ k,if F k=Z then w k else 0) else 0 := by
    simp_rw [ite_sum_zero]; rw [sum_comm]
    apply sum_congr rfl; intro k _; rw [sum_eq_single (F k)]
    · simp
    · intro Y _ ne; simp [Ne.symm ne]
    · simp

/-- **Subset tests identify exactly the individual fiber laws.** In a finite random
directory, observe for every marked key and every probe set the probability that the whole
probe shares its bucket. Two mixtures have identical readings exactly when the complete
fiber at every marked key has the same marginal distribution under both. The argument needs
only finite signed weights, and address and seed alphabets can differ across mixtures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan uses random
hash functions for dictionaries. The converse identification of complete marginal fiber laws from
subset probes is proved here. -/
theorem marginal [DecidableEq I] {C S T : Type*} [DecidableEq C] [Fintype S] [Fintype T]
    (h : S → I → B) (g : T → I → C) (p : S → ℝ) (q : T → ℝ) :
    (∀ i A,(∑ s,if A⊆fiber (h s) i then p s else 0)=(∑ t,if A⊆fiber (g t) i then q t else 0)) ↔
      ∀ i A,(∑ s,if fiber (h s) i=A then p s else 0)=(∑ t,if fiber (g t) i=A then q t else 0) := by
  classical
  let H := fun i A ↦ ∑ s,if fiber (h s) i=A then p s else 0
  let G := fun i A ↦ ∑ t,if fiber (g t) i=A then q t else 0
  constructor
  · intro law i; let bad := univ.filter (fun A ↦ H i A≠G i A)
    by_contra! differs; obtain ⟨A,ne⟩ := differs
    have ba : A∈bad := mem_filter.mpr ⟨mem_univ _,ne⟩
    obtain ⟨D,mem,great⟩ := exists_max_image bad Finset.card ⟨A,ba⟩
    have all := law i D
    rw [zeta (fun s ↦ fiber (h s) i) p D,zeta (fun t ↦ fiber (g t) i) q D] at all
    change (∑ Z : Finset I,if D⊆Z then H i Z else 0)=
      (∑ Z : Finset I,if D⊆Z then G i Z else 0) at all
    have others Z (ne : Z≠D) : (if D⊆Z then H i Z else 0)=(if D⊆Z then G i Z else 0) := by
      by_cases sub : D⊆Z
      · simp only [ite_eq_left sub]; by_contra e; have bz : Z∈bad := mem_filter.mpr ⟨mem_univ _,e⟩
        exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)).not_ge (great Z bz)
      · simp [sub]
    have rem := sum_congr (s₁ := univ.erase D) rfl (fun Z hz ↦ others Z (mem_erase.mp hz).1)
    rw [← sum_erase_add univ _ (mem_univ D),
      ← sum_erase_add univ (fun Z ↦ if D⊆Z then G i Z else 0) (mem_univ D),rem] at all
    apply (mem_filter.mp mem).2; simp only [Subset.rfl,ite_true] at all; linarith only [all,
      sum_erase_add univ (fun Z ↦ if D⊆Z then G i Z else 0) (mem_univ D)]
  · intro eq i A
    rw [zeta (fun s ↦ fiber (h s) i) p A,zeta (fun t ↦ fiber (g t) i) q A]
    simp_rw [eq i]

/-- **Individual collision probes need not resolve joint collision events.** Take
four keys in two disjoint pairs and a fair seed bit. One directory merges both pairs or
neither; the other merges exactly one of the two. Every anchored subset probe has the same
success count in both mixtures, but the event of merging both pairs has counts one and zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random hash functions and dictionary collisions, pp. 64, 66–67. Vadhan models
random hash functions. The paired four-key counterexample for joint identification is constructed
here. -/
theorem hiddenCorrelation :
    let h := fun (s : Bool) (x : Bool × Bool) ↦ (x.1,if s then false else x.2)
    let g := fun (s : Bool) (x : Bool × Bool) ↦ (x.1,if s ^^ x.1 then false else x.2)
    (∀ i A,(univ.filter (fun s ↦ A⊆fiber (h s) i)).card=
      (univ.filter (fun s ↦ A⊆fiber (g s) i)).card) ∧
      let both := fun (f : Bool × Bool → Bool × Bool) ↦
        f (false,false)=f (false,true) ∧ f (true,false)=f (true,true)
      (univ.filter (fun s ↦ both (h s))).card=1 ∧ (univ.filter (fun s ↦ both (g s))).card=0 := by
  decide

end MathlibExt.Combinatorics.RandomDirectoryFiberMarginals
