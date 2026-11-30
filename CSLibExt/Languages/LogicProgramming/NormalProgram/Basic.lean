/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Monotone.Defs

/-!
# Finite ground normal logic programs

A *normal rule* `A₀ ← A₁, …, Aₘ, not Aₘ₊₁, …, not Aₙ` has a head atom `A₀`, positive body atoms
`A₁, …, Aₘ` and negated body atoms `Aₘ₊₁, …, Aₙ`; a *normal program* is a finite set of such rules
over a type `α` of ground atoms. The body of a rule is a conjunction (it is read as formula (8) of
Lifschitz), so order and repetition of body atoms carry no meaning: bodies are finite sets, and
`NormalRule.ofLists` builds a rule from the list form of rule (1).

This file is the finite, executable layer. An interpretation is a finite set `I : Finset α` of
atoms, those taken to be true. Body satisfaction, rule satisfaction and models are decidable, and
the immediate-consequence operator `T_P` is computable. Negated body atoms are allowed throughout,
so `T_P` is in general not monotone; only definite programs, which have no negated body atoms,
get a monotonicity theorem. The companion file
`CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics` defines the same notions for
arbitrary sets of atoms and relates the two layers.

## Main definitions

- `NormalRule α`: a ground normal rule; `NormalRule.ofLists` builds one from lists.
- `NormalProgram α`: a finite set of ground normal rules.
- `NormalRule.FinBodyHolds`, `NormalRule.FinSatisfies`, `NormalProgram.IsFinModel`: body
  satisfaction, rule satisfaction and models for a finite interpretation.
- `NormalRule.IsDefinite`, `NormalProgram.IsDefinite`: no negated body atoms.
- `NormalProgram.finImmediateConsequence`: the immediate-consequence operator `T_P`.
- `NormalProgram.finSplitConsequence`: the operator `C_P(J, K)` that reads positive body atoms in
  `J` and negated body atoms in `K`, so that `T_P(I) = C_P(I, I)`.
- `NormalProgram.heads`, `NormalProgram.atoms`: the heads and all atoms of a program.

## Main results

- `NormalProgram.isFinModel_iff_finImmediateConsequence_subset`: the models of `P` are exactly
  the pre-fixed points of `T_P`.
- `NormalProgram.finSplitConsequence_mono_left`, `NormalProgram.finSplitConsequence_anti_right`:
  `C_P` is monotone in its first argument and antitone in its second.
- `NormalProgram.monotone_finImmediateConsequence_of_isDefinite`: `T_P` is monotone for a
  definite program.
- `NormalProgram.not_monotone_finImmediateConsequence`: `T_P` of the one-rule program
  `p ← not q` is not monotone, even when `p = q`.
- `NormalProgram.isFinModel_inter_atoms_iff`, `NormalProgram.finImmediateConsequence_inter_atoms`:
  only the atoms of `P` matter for model status and for `T_P`.

## References

- V. Lifschitz, *Twelve Definitions of a Stable Model*, ICLP 2008: rule (1) and programs with
  finitely many rules (Section 1), formula (8) (Section 4), satisfaction of a program
  (Section 6, footnote 1).
- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, 2004/2005:
  normal and definite programs (Definition 2.1), `T_P` (Definition 2.4), models as pre-fixed points
  (Proposition 2.5), monotonicity of `T_P` for definite programs (proof of Proposition 2.7).
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- **Ground normal rule.** The rule $A_0 \leftarrow A_1, \dots, A_m, \mathit{not}\ A_{m+1}, \dots,
\mathit{not}\ A_n$ over a type $\alpha$ of ground atoms has the head $A_0$, the finite set
$\{A_1, \dots, A_m\}$ of positive body atoms and the finite set $\{A_{m+1}, \dots, A_n\}$ of negated
body atoms. -/
structure NormalRule (α : Type*) where
  /-- The head $A_0$. -/
  head : α
  /-- The positive body atoms $A_1, \dots, A_m$. -/
  pos : Finset α
  /-- The negated body atoms $A_{m+1}, \dots, A_n$. -/
  neg : Finset α
  deriving DecidableEq

/-- **Finite ground normal program.** A finite set of ground normal rules over a type $\alpha$ of
ground atoms. -/
abbrev NormalProgram (α : Type*) := Finset (NormalRule α)

namespace NormalRule

/-- The rule with head `head`, positive body atoms `pos` and negated body atoms `neg`, given as
lists in the form of rule (1). -/
@[simps]
def ofLists [DecidableEq α] (head : α) (pos neg : List α) : NormalRule α where
  head := head
  pos := pos.toFinset
  neg := neg.toFinset

/-- **Body satisfaction, finite layer.** The body of `r` holds in the finite interpretation `I` if
every positive body atom is in `I` and no negated body atom is in `I`. -/
def FinBodyHolds (r : NormalRule α) (I : Finset α) : Prop :=
  (∀ a ∈ r.pos, a ∈ I) ∧ ∀ a ∈ r.neg, a ∉ I

instance [DecidableEq α] (r : NormalRule α) (I : Finset α) : Decidable (r.FinBodyHolds I) :=
  inferInstanceAs (Decidable ((∀ a ∈ r.pos, a ∈ I) ∧ ∀ a ∈ r.neg, a ∉ I))

/-- **Rule satisfaction, finite layer.** The finite interpretation `I` satisfies `r`, read as the
formula $A_1 \wedge \dots \wedge A_m \wedge \neg A_{m+1} \wedge \dots \wedge \neg A_n \to A_0$, if
the head of `r` is in `I` whenever the body of `r` holds in `I`. -/
def FinSatisfies (r : NormalRule α) (I : Finset α) : Prop :=
  r.FinBodyHolds I → r.head ∈ I

instance [DecidableEq α] (r : NormalRule α) (I : Finset α) : Decidable (r.FinSatisfies I) :=
  inferInstanceAs (Decidable (r.FinBodyHolds I → r.head ∈ I))

/-- **Definite rule.** A rule is definite if it has no negated body atoms. -/
def IsDefinite (r : NormalRule α) : Prop :=
  r.neg = ∅

instance (r : NormalRule α) : Decidable r.IsDefinite :=
  decidable_of_iff (r.neg.card = 0) Finset.card_eq_zero

/-- Rule satisfaction unfolds to formula (8): if every positive body atom is in `I` and no negated
body atom is in `I`, then the head is in `I`. -/
theorem finSatisfies_iff (r : NormalRule α) (I : Finset α) :
    r.FinSatisfies I ↔ ((∀ a ∈ r.pos, a ∈ I) ∧ (∀ a ∈ r.neg, a ∉ I) → r.head ∈ I) := by
  exact Iff.rfl

/-- A rule built from lists is definite if and only if its list of negated atoms is empty. -/
theorem isDefinite_ofLists_iff [DecidableEq α] (head : α) (pos neg : List α) :
    (ofLists head pos neg).IsDefinite ↔ neg = [] := by
  unfold IsDefinite
  rw [ofLists_neg]
  exact List.toFinset_eq_empty_iff neg

/-- The body of a definite rule holds in `I` if and only if its positive body is contained in
`I`. -/
theorem finBodyHolds_iff_of_isDefinite {r : NormalRule α} (hr : r.IsDefinite) (I : Finset α) :
    r.FinBodyHolds I ↔ r.pos ⊆ I := by
  unfold IsDefinite at hr
  constructor
  · intro h a ha
    exact h.1 a ha
  · intro h
    refine ⟨fun a ha => h ha, ?_⟩
    intro a ha
    rw [hr] at ha
    exact absurd ha (Finset.notMem_empty a)

end NormalRule

namespace NormalProgram

/-- **Model, finite layer.** The finite interpretation `I` is a model of `P` if it satisfies every
rule of `P`. -/
def IsFinModel (P : NormalProgram α) (I : Finset α) : Prop :=
  ∀ r ∈ P, r.FinSatisfies I

instance [DecidableEq α] (P : NormalProgram α) (I : Finset α) : Decidable (P.IsFinModel I) :=
  inferInstanceAs (Decidable (∀ r ∈ P, r.FinSatisfies I))

/-- **Definite program.** A program is definite if all of its rules are definite. -/
def IsDefinite (P : NormalProgram α) : Prop :=
  ∀ r ∈ P, r.IsDefinite

instance (P : NormalProgram α) : Decidable P.IsDefinite :=
  inferInstanceAs (Decidable (∀ r ∈ P, r.IsDefinite))

variable [DecidableEq α]

/-- The heads of the rules of `P`. -/
def heads (P : NormalProgram α) : Finset α :=
  P.image NormalRule.head

/-- The atoms of `P`: every head, positive body atom and negated body atom of a rule of `P`. -/
def atoms (P : NormalProgram α) : Finset α :=
  P.biUnion fun r => insert r.head (r.pos ∪ r.neg)

/-- **Immediate-consequence operator, finite layer.** `T_P(I)` is the finite set of heads of the
rules of `P` whose body holds in `I`. -/
def finImmediateConsequence (P : NormalProgram α) (I : Finset α) : Finset α :=
  (P.filter fun r => r.FinBodyHolds I).image NormalRule.head

/-- **Split immediate-consequence operator, finite layer.** `C_P(J, K)` is the finite set of heads
of the rules of `P` whose positive body atoms are all in `J` and whose negated body atoms are all
outside `K`. -/
def finSplitConsequence (P : NormalProgram α) (J K : Finset α) : Finset α :=
  (P.filter fun r => (∀ a ∈ r.pos, a ∈ J) ∧ ∀ a ∈ r.neg, a ∉ K).image NormalRule.head

/-- An atom of `P` is a head, a positive body atom or a negated body atom of a rule of `P`. -/
@[simp]
theorem mem_atoms {P : NormalProgram α} {a : α} :
    a ∈ P.atoms ↔ ∃ r ∈ P, a = r.head ∨ a ∈ r.pos ∨ a ∈ r.neg := by
  simp [atoms]

theorem head_mem_atoms {P : NormalProgram α} {r : NormalRule α} (hr : r ∈ P) :
    r.head ∈ P.atoms := by
  rw [mem_atoms]
  exact ⟨r, hr, Or.inl rfl⟩

theorem pos_subset_atoms {P : NormalProgram α} {r : NormalRule α} (hr : r ∈ P) :
    r.pos ⊆ P.atoms := by
  intro a ha
  rw [mem_atoms]
  exact ⟨r, hr, Or.inr (Or.inl ha)⟩

theorem neg_subset_atoms {P : NormalProgram α} {r : NormalRule α} (hr : r ∈ P) :
    r.neg ⊆ P.atoms := by
  intro a ha
  rw [mem_atoms]
  exact ⟨r, hr, Or.inr (Or.inr ha)⟩

theorem heads_subset_atoms (P : NormalProgram α) : P.heads ⊆ P.atoms := by
  intro a ha
  unfold heads at ha
  rw [Finset.mem_image] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact head_mem_atoms hr

/-- `a ∈ T_P(I)` if and only if some rule of `P` with head `a` has its body holding in `I`. -/
@[simp]
theorem mem_finImmediateConsequence {P : NormalProgram α} {I : Finset α} {a : α} :
    a ∈ P.finImmediateConsequence I ↔ ∃ r ∈ P, r.FinBodyHolds I ∧ r.head = a := by
  unfold finImmediateConsequence
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, heq⟩
    rw [Finset.mem_filter] at hr
    exact ⟨r, hr.1, hr.2, heq⟩
  · rintro ⟨r, hr, hb, heq⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hb⟩, heq⟩

/-- `a ∈ C_P(J, K)` if and only if some rule of `P` with head `a` has all positive body atoms in
`J` and all negated body atoms outside `K`. -/
@[simp]
theorem mem_finSplitConsequence {P : NormalProgram α} {J K : Finset α} {a : α} :
    a ∈ P.finSplitConsequence J K ↔
      ∃ r ∈ P, ((∀ b ∈ r.pos, b ∈ J) ∧ ∀ b ∈ r.neg, b ∉ K) ∧ r.head = a := by
  unfold finSplitConsequence
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, heq⟩
    rw [Finset.mem_filter] at hr
    exact ⟨r, hr.1, hr.2, heq⟩
  · rintro ⟨r, hr, hb, heq⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hb⟩, heq⟩

/-- `T_P(I) = C_P(I, I)`. -/
theorem finImmediateConsequence_eq_finSplitConsequence (P : NormalProgram α) (I : Finset α) :
    P.finImmediateConsequence I = P.finSplitConsequence I I := by
  ext a
  rw [mem_finImmediateConsequence, mem_finSplitConsequence]
  exact Iff.rfl

/-- `T_P(I)` consists of heads of rules of `P`. -/
theorem finImmediateConsequence_subset_heads (P : NormalProgram α) (I : Finset α) :
    P.finImmediateConsequence I ⊆ P.heads := by
  intro a ha
  rw [mem_finImmediateConsequence] at ha
  obtain ⟨r, hr, _, rfl⟩ := ha
  exact Finset.mem_image.mpr ⟨r, hr, rfl⟩

/-- **Models are the pre-fixed points of `T_P`.** A finite interpretation `I` is a model of the
normal program `P` if and only if `T_P(I) ⊆ I`. (Hitzler, Proposition 2.5.) -/
theorem isFinModel_iff_finImmediateConsequence_subset {P : NormalProgram α} {I : Finset α} :
    P.IsFinModel I ↔ P.finImmediateConsequence I ⊆ I := by
  constructor
  · intro h a ha
    rw [mem_finImmediateConsequence] at ha
    obtain ⟨r, hr, hb, rfl⟩ := ha
    exact h r hr hb
  · intro h r hr hb
    apply h
    rw [mem_finImmediateConsequence]
    exact ⟨r, hr, hb, rfl⟩

/-- `C_P(J, K)` is monotone in `J`. -/
theorem finSplitConsequence_mono_left (P : NormalProgram α) {J J' : Finset α} (K : Finset α)
    (h : J ⊆ J') : P.finSplitConsequence J K ⊆ P.finSplitConsequence J' K := by
  intro a ha
  simp only [mem_finSplitConsequence] at ha ⊢
  obtain ⟨r, hr, ⟨hpos, hneg⟩, rfl⟩ := ha
  exact ⟨r, hr, ⟨fun b hb ↦ h (hpos b hb), hneg⟩, rfl⟩

/-- `C_P(J, K)` is antitone in `K`. -/
theorem finSplitConsequence_anti_right (P : NormalProgram α) (J : Finset α) {K K' : Finset α}
    (h : K ⊆ K') : P.finSplitConsequence J K' ⊆ P.finSplitConsequence J K := by
  intro a ha
  simp only [mem_finSplitConsequence] at ha ⊢
  obtain ⟨r, hr, ⟨hpos, hneg⟩, rfl⟩ := ha
  exact ⟨r, hr, ⟨hpos, fun b hb hmem ↦ hneg b hb (h hmem)⟩, rfl⟩

/-- For a definite program, `C_P(J, K)` does not depend on `K`. -/
theorem finSplitConsequence_eq_of_isDefinite {P : NormalProgram α} (hP : P.IsDefinite)
    (J K K' : Finset α) : P.finSplitConsequence J K = P.finSplitConsequence J K' := by
  ext a
  simp only [mem_finSplitConsequence]
  constructor
  · rintro ⟨r, hr, ⟨hpos, -⟩, rfl⟩
    refine ⟨r, hr, ⟨hpos, ?_⟩, rfl⟩
    intro b hb _
    have hneg : r.neg = ∅ := hP r hr
    rw [hneg] at hb
    exact absurd hb (Finset.notMem_empty b)
  · rintro ⟨r, hr, ⟨hpos, -⟩, rfl⟩
    refine ⟨r, hr, ⟨hpos, ?_⟩, rfl⟩
    intro b hb _
    have hneg : r.neg = ∅ := hP r hr
    rw [hneg] at hb
    exact absurd hb (Finset.notMem_empty b)

/-- **`T_P` is monotone for a definite program.** (The monotonicity part of the proof of Hitzler,
Proposition 2.7.) -/
theorem monotone_finImmediateConsequence_of_isDefinite {P : NormalProgram α}
    (hP : P.IsDefinite) : Monotone P.finImmediateConsequence := by
  intro J J' h
  simp only [finImmediateConsequence_eq_finSplitConsequence]
  rw [finSplitConsequence_eq_of_isDefinite hP J' J' J]
  exact finSplitConsequence_mono_left P J h

/-- **`T_P` of a normal program need not be monotone.** For any atoms `p` and `q`, not
necessarily distinct, the immediate-consequence operator of `p ← not q` is not monotone. -/
theorem not_monotone_finImmediateConsequence (p q : α) :
    ¬Monotone (finImmediateConsequence ({NormalRule.ofLists p [] [q]} : NormalProgram α)) := by
  intro hmono
  have hsub := hmono (Finset.empty_subset ({q} : Finset α))
  have hmem : p ∈ finImmediateConsequence
      ({NormalRule.ofLists p [] [q]} : NormalProgram α) ∅ := by
    simp only [mem_finImmediateConsequence]
    refine ⟨NormalRule.ofLists p [] [q], Finset.mem_singleton_self _, ⟨?_, ?_⟩, rfl⟩
    · intro a ha
      rw [NormalRule.ofLists_pos, List.toFinset_nil] at ha
      exact absurd ha (Finset.notMem_empty a)
    · intro a _ hmem
      exact absurd hmem (Finset.notMem_empty a)
  have hnmem : p ∉ finImmediateConsequence
      ({NormalRule.ofLists p [] [q]} : NormalProgram α) {q} := by
    simp only [mem_finImmediateConsequence]
    rintro ⟨r, hr, ⟨-, hneg⟩, -⟩
    rw [Finset.mem_singleton] at hr
    subst hr
    have hqmem : q ∈ (NormalRule.ofLists p [] [q]).neg := by
      rw [NormalRule.ofLists_neg, List.mem_toFinset, List.mem_singleton]
    exact hneg q hqmem (Finset.mem_singleton_self q)
  exact hnmem (hsub hmem)

/-- Over a nonempty type of atoms, `T_P` is not monotone for every normal program. -/
theorem not_forall_monotone_finImmediateConsequence [Nonempty α] :
    ¬∀ P : NormalProgram α, Monotone P.finImmediateConsequence := by
  intro hall
  obtain ⟨p⟩ := (inferInstance : Nonempty α)
  exact not_monotone_finImmediateConsequence p p (hall _)

/-- Only the atoms of `P` matter for the body of a rule of `P`. -/
theorem finBodyHolds_inter_atoms_iff {P : NormalProgram α} {r : NormalRule α} (hr : r ∈ P)
    (I : Finset α) : r.FinBodyHolds (I ∩ P.atoms) ↔ r.FinBodyHolds I := by
  have hpos := pos_subset_atoms hr
  have hneg := neg_subset_atoms hr
  unfold NormalRule.FinBodyHolds
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      exact (Finset.mem_inter.mp (h1 a ha)).1
    · intro a ha hmem
      exact h2 a ha (Finset.mem_inter.mpr ⟨hmem, hneg ha⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      exact Finset.mem_inter.mpr ⟨h1 a ha, hpos ha⟩
    · intro a ha hmem
      exact h2 a ha (Finset.mem_inter.mp hmem).1

/-- A finite interpretation is a model of `P` if and only if its restriction to the atoms of `P`
is. -/
theorem isFinModel_inter_atoms_iff (P : NormalProgram α) (I : Finset α) :
    P.IsFinModel (I ∩ P.atoms) ↔ P.IsFinModel I := by
  unfold NormalProgram.IsFinModel NormalRule.FinSatisfies
  constructor
  · intro h r hr hb
    have hb' : r.FinBodyHolds (I ∩ P.atoms) :=
      (finBodyHolds_inter_atoms_iff hr I).mpr hb
    exact (Finset.mem_inter.mp (h r hr hb')).1
  · intro h r hr hb
    have hb' : r.FinBodyHolds I := (finBodyHolds_inter_atoms_iff hr I).mp hb
    exact Finset.mem_inter.mpr ⟨h r hr hb', head_mem_atoms hr⟩

/-- `T_P` of a finite interpretation depends only on its restriction to the atoms of `P`. -/
theorem finImmediateConsequence_inter_atoms (P : NormalProgram α) (I : Finset α) :
    P.finImmediateConsequence (I ∩ P.atoms) = P.finImmediateConsequence I := by
  ext a
  simp only [mem_finImmediateConsequence]
  constructor
  · rintro ⟨r, hr, hb, rfl⟩
    exact ⟨r, hr, (finBodyHolds_inter_atoms_iff hr I).mp hb, rfl⟩
  · rintro ⟨r, hr, hb, rfl⟩
    exact ⟨r, hr, (finBodyHolds_inter_atoms_iff hr I).mpr hb, rfl⟩

end NormalProgram

end Cslib.LogicProgramming
