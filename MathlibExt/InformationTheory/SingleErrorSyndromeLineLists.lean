/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Single-error lists from check-column lines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan asks about linear codes, their weights and parity
checks. The exact finite-field explanation count, including zero columns and the no-error word, is
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleErrorSyndromeLineLists
open Finset
variable {I F V : Type*} [Fintype I] [Fintype F] [Field F] [DecidableEq F]
variable [AddCommGroup V] [Module F V] [DecidableEq V]

/-- **Single nonzero error explanations.** A ticket names the affected coordinate and
its nonzero additive error magnitude. It explains the observed check vector precisely when
the corresponding multiple of that coordinate's check column equals the observation.
The all-clean word is kept separately, not represented once per coordinate by zero errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. The source gives linear parity constraints. This
finite-field count models a single altered symbol. -/
def errors (C : I → V) (z : V) := (univ : Finset (I × F)).filter (fun e ↦ e.2 ≠ 0 ∧ e.2 • C e.1=z)

open Classical in
/-- **All syndrome lists of radius one.** For a nonzero syndrome on a finite coordinate
set over a finite field, a contributing column is necessarily nonzero and supplies exactly
one scalar. The number of explanations equals the number of column lines incident with the
syndrome, counting repeated lines once per coordinate. At zero the no-error explanation
adds one to the number of zero columns times the number of nonzero field elements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. Vadhan asks for relations between linear-code distance and
parity checks. This fiber count includes degenerate columns rather than assuming a Hamming code.
-/
theorem counts (C : I → V) (z : V) :
    (if z=0 then 1 else 0)+(errors (F := F) C z).card=
    if z=0 then 1+#{i | C i=0}*(Fintype.card F-1) else #{i | ∃ t : F,t • C i=z} := by
  classical
  by_cases zero : z=0
  · subst z; simp only [ite_true]; congr 1
    have eq : errors (F := F) C 0=(univ.filter (fun i ↦ C i=0)) ×ˢ (univ.erase (0:F)) := by
      ext e; simp only [errors,mem_filter,mem_univ,true_and,mem_product,mem_erase];
      rw [smul_eq_zero]; tauto
    rw [eq,card_product,card_erase_of_mem (mem_univ _),card_univ]
  · simp only [ite_eq_right zero,zero_add]; apply card_bij (fun e _ ↦ e.1)
    · rintro ⟨i,t⟩ h; exact mem_filter.mpr ⟨mem_univ _,t,(mem_filter.mp h).2.2⟩
    · rintro ⟨i,t⟩ a ⟨j,u⟩ b eq; change i=j at eq; subst j
      have ht := (mem_filter.mp a).2.2; have hu := (mem_filter.mp b).2.2
      have nz : C i ≠ 0 := by intro e; simp [e] at ht; exact zero ht.symm
      have eq : (t-u) • C i=0 := by rw [sub_smul,ht,hu,sub_self]
      have same := (smul_eq_zero.mp eq).resolve_right nz; simp [sub_eq_zero.mp same]
    · intro i h; obtain ⟨t,ht⟩ := (mem_filter.mp h).2
      refine ⟨(i,t),mem_filter.mpr ⟨mem_univ _,?_,ht⟩,rfl⟩; intro e
      change t=0 at e; rw [e,zero_smul] at ht; exact zero ht.symm

omit [Fintype I] [Fintype F] [DecidableEq F] [DecidableEq V] in
/-- **Criterion for unique single-error identification.** Over a field, every explanation,
including no error, is distinguishable by its syndrome iff every column is nonzero and no two
distinct coordinates have equal nonzero scalar multiples. Thus the condition is about projective
column directions, not merely about unequal column vectors. It also covers empty coordinate sets
and does not assume that every syndrome is reachable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problems 5.4–5.5, pp. 160–162. The source discusses systematic encodings and linear checks.
This projective-line uniqueness test is derived here for a one-symbol error budget. -/
theorem unique (C : I → V) :
    Function.Injective (fun e : Option (I × {t : F // t ≠ 0}) ↦
        e.elim 0 (fun p ↦ p.2.val • C p.1)) ↔
      (∀ i,C i ≠ 0) ∧ ∀ i j : I,i ≠ j → ∀ t u : F,t ≠ 0 → u ≠ 0 → t • C i ≠ u • C j := by
  constructor
  · intro inj; constructor
    · intro i h; have eq := @inj none (some (i,⟨1,one_ne_zero⟩)) (by simp [h]); contradiction
    · intro i j ne t u ht hu same; have eq := @inj (some (i,⟨t,ht⟩)) (some (j,⟨u,hu⟩)) same
      exact ne (by simpa using congrArg (fun a ↦ (a.map Prod.fst)) eq)
  · rintro ⟨nonzero,separate⟩ e f same; cases e with
    | none => cases f with
      | none => rfl
      | some f => exact False.elim ((smul_ne_zero f.2.property (nonzero f.1)) same.symm)
    | some e => cases f with
      | none => exact False.elim ((smul_ne_zero e.2.property (nonzero e.1)) same)
      | some f =>
        change e.2.val • C e.1=f.2.val • C f.1 at same
        have ij : e.1=f.1 := by
          by_contra no; exact separate _ _ no _ _ e.2.property f.2.property same
        apply congrArg some; apply Prod.ext ij; apply Subtype.ext
        rw [ij] at same; exact smul_left_injective F (nonzero _) same

end MathlibExt.InformationTheory.SingleErrorSyndromeLineLists
