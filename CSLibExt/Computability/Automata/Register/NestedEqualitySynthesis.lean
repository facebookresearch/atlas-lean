/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.CertificateSynthesis
public import CSLibExt.Computability.Automata.Register.HomogeneousSynthesis
public import CSLibExt.Computability.Automata.Register.NestedEqualityAtoms

/-!
# Theorems 2 and 3 for homogeneous structures and nested equality atoms

This module combines homogeneous finite-vocabulary synthesis (`HomogeneousSynthesis`),
certificate-based one-register determinization (`CertificateSynthesis`), and the nested-equality
domain (`NestedEqualityAtoms`) to establish the remaining syntactic instances of Theorems 2 and 3
of Klin, Lasota, and Toruńczyk (FoSSaCS 2021):

* `oneNra_and_coOneNra_imp_dra_of_homogeneous`: **Theorem 2** over any homogeneous structure over a
  finite relational vocabulary that admits WQO, with *no* least-support or subsupport hypothesis.
* `homogeneous_nestedEqStructure`, `hasSubsupports_nestedEqStructure`: nested equality atoms
  `(Atom₁ × Atom₂, =₁, =)` are homogeneous and have exact subsupports, even though least supports
  (`SupportIntersection`) fail on `(ℕ × ℕ, =₁, =)`.
* `draRecognizable_iff_orbitFinite_nerodeClass_nestedEq`: **Theorem 3** (both directions, syntactic
  deterministic register automata) over nested equality atoms `(Atom₁ × Atom₂, =₁, =)`.
* `oneNra_and_coOneNra_imp_dra_nestedEq`: **Theorem 2** (syntactic deterministic register automata
  for both `L` and `Lᶜ`) over nested equality atoms `(Atom₁ × Atom₂, =₁, =)`.

Together with `MyhillNerode` (equality atoms) and `OrderedAtoms` (dense linear orders), this covers
all three data domains introduced in Section 2 of the paper.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 4, 5, and 8, Theorems 2 and 3.
* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Log. Methods Comput.
  Sci. 10(3), 2014, Theorems 3.8 and 6.4.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### General homogeneous Theorem 2 without support assumptions -/

/-- **Theorem 2 (homogeneous finite-vocabulary form)** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021):
over any homogeneous structure `M` over a finite relational vocabulary `(Σ k, Sig k)` that admits
WQO, if a data language `L` and its complement are both recognized by one-register
nondeterministic automata, then both are recognized by syntactic deterministic register automata.
No least-support or subsupport hypothesis is required. -/
theorem oneNra_and_coOneNra_imp_dra_of_homogeneous
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite (Σ k, Sig k)] [Finite S]
    {M : RelStructure Sig Atom} (hM : Homogeneous M) (hwqo : AdmitsWQO M)
    {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards hwqo hM.oligomorphic hM.qfOrbitGuards hL hLc

/-! ### Homogeneity and exact subsupports for nested equality atoms -/

/-- Nested equality atoms `(Atom₁ × Atom₂, =₁, =)` are homogeneous. -/
theorem homogeneous_nestedEqStructure (Atom₁ Atom₂ : Type*) :
    Homogeneous (nestedEqStructure Atom₁ Atom₂) := by
  rw [homogeneous_iff_forall_sameDiagram]
  intro n u v hdiag
  refine exists_relAut_smul_eq_of_eq_iff u v hdiag.1 fun i j => ?_
  exact hdiag.2 2 .eqFst ![i, j]

/-- Nested equality atoms `(Atom₁ × Atom₂, =₁, =)` satisfy `HasSubsupports` when both factors are
infinite. -/
theorem hasSubsupports_nestedEqStructure (Atom₁ Atom₂ : Type*)
    [Infinite Atom₁] [Infinite Atom₂] :
    HasSubsupports (RelAut (nestedEqStructure Atom₁ Atom₂)) (Atom₁ × Atom₂) := by
  classical
  intro U S
  let R := (U.image Prod.fst ∩ S.image Prod.fst) \ (U ∩ S).image Prod.fst
  have hrep : ∀ a ∈ R, ∃ p, p ∈ S ∧ p.1 = a := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
    exact ⟨p, hp, rfl⟩
  choose rep hrepS hrep1 using hrep
  refine ⟨(U ∩ S) ∪ R.attach.image (fun a => rep a.1 a.2), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_inter.mp hp).2
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
      exact hrepS _ _
  · have hRU : R.card ≤ (U \ S).card := by
      refine Finset.card_le_card_of_surjOn Prod.fst fun a ha => ?_
      obtain ⟨haUS, haI⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp haUS).1
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hp, fun hpS =>
        haI (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hp, hpS⟩))⟩), rfl⟩
    calc ((U ∩ S) ∪ R.attach.image (fun a => rep a.1 a.2)).card
        ≤ (U ∩ S).card + (R.attach.image fun a => rep a.1 a.2).card := Finset.card_union_le _ _
      _ ≤ (U ∩ S).card + R.card :=
          Nat.add_le_add_left (Finset.card_image_le.trans Finset.card_attach.le) _
      _ ≤ (U ∩ S).card + (U \ S).card := Nat.add_le_add_left hRU _
      _ = U.card := by rw [add_comm, Finset.card_sdiff_add_card_inter]
  · intro π hπ
    have h₁ : ∀ p ∈ U, p ∈ S → π • p = p := fun p hpU hpS =>
      hπ p (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpU, hpS⟩))
    have h₂ : ∀ a ∈ U.image Prod.fst, a ∈ S.image Prod.fst → RelAut.fstPerm π a = a := by
      intro a haU haS
      by_cases haI : a ∈ (U ∩ S).image Prod.fst
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haI
        rw [RelAut.fstPerm_apply π p.1 p.2, Prod.mk.eta,
          h₁ p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2]
      · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨haU, haS⟩, haI⟩
        have hfix : π • rep a haR = rep a haR :=
          hπ _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨a, haR⟩, Finset.mem_attach _ _, rfl⟩))
        have h := RelAut.fstPerm_apply π (rep a haR).1 (rep a haR).2
        rw [Prod.mk.eta, hfix, hrep1] at h
        exact h
    exact mem_closure_stabilizers_nestedEq U S π h₁ h₂

/-! ### Theorems 2 and 3 over nested equality atoms -/

/-- **Theorem 3 over nested equality atoms `(Atom₁ × Atom₂, =₁, =)`** (Klin, Lasota, and
Toruńczyk, FoSSaCS 2021) with `Atom₁` and `Atom₂` infinite and a finite label set `S`: an
equivariant data language is recognized by a syntactic deterministic register automaton if and only
if its Myhill–Nerode quotient is orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_nestedEq
    {Atom₁ Atom₂ S : Type*} [Infinite Atom₁] [Infinite Atom₂] [Finite S]
    {L : Language (S × (Atom₁ × Atom₂))}
    (hL : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L) :
    IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L ↔
      OrbitFinite (RelAut (nestedEqStructure Atom₁ Atom₂)) (Atom₁ × Atom₂)
        (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_of_homogeneous
    (homogeneous_nestedEqStructure Atom₁ Atom₂)
    (hasSubsupports_nestedEqStructure Atom₁ Atom₂).hasBoundedSubsupports hL

/-- **Theorem 3 over `(ℕ × ℕ, =₁, =)`**: for a finite label set `S`, an equivariant data language
over `(ℕ × ℕ, =₁, =)` is recognized by a deterministic register automaton if and only if its
Myhill–Nerode quotient is orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_nestedEq_nat
    {S : Type*} [Finite S] {L : Language (S × (ℕ × ℕ))}
    (hL : IsEquivariantLang (RelAut (nestedEqStructure ℕ ℕ)) L) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ↔
      OrbitFinite (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ)
        (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_nestedEq hL

/-- **Theorem 2 over nested equality atoms `(Atom₁ × Atom₂, =₁, =)`** (Klin, Lasota, and
Toruńczyk, FoSSaCS 2021): for a finite label set `S`, if a data language and its complement are
both recognized by one-register nondeterministic automata, then both are recognized by syntactic
deterministic register automata. -/
theorem oneNra_and_coOneNra_imp_dra_nestedEq
    {Atom₁ Atom₂ S : Type*} [Finite S] {L : Language (S × (Atom₁ × Atom₂))}
    (hL : IsOneNRARecognizable (nestedEqStructure Atom₁ Atom₂) L)
    (hLc : IsOneNRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ) :
    IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L ∧
      IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_homogeneous
    (homogeneous_nestedEqStructure Atom₁ Atom₂) (admitsWQO_nestedEqStructure Atom₁ Atom₂) hL hLc

/-- **Theorem 2 over `(ℕ × ℕ, =₁, =)`**: for a finite label set `S`, if a data language over
`(ℕ × ℕ, =₁, =)` and its complement are both recognized by one-register nondeterministic automata,
then both are recognized by deterministic register automata. -/
theorem oneNra_and_coOneNra_imp_dra_nestedEq_nat
    {S : Type*} [Finite S] {L : Language (S × (ℕ × ℕ))}
    (hL : IsOneNRARecognizable (nestedEqStructure ℕ ℕ) L)
    (hLc : IsOneNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ∧
      IsDRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_nestedEq hL hLc

end Cslib.Automata.Register
