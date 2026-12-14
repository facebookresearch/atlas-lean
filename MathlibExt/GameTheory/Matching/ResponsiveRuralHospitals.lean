/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.ProposerOptimal
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sigma
public import MathlibExt.GameTheory.Matching.ResidentDeferredAcceptance

/-! Minimal downstream derivation of the three parts of the rural hospitals theorem,
using the two different roles of slots: count occupied positions and compare at an optimum.
Source: Roth (1986), Lemma 1 and Theorem; Handbook of Computational Social Choice, Thm 14.5. -/
@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions
open RuralHospitals
variable {S C : Type*} [Fintype S] [Finite C] {q : C → ℕ}
variable {sp : MPrefsSingle S C} {cp : WPrefsSingle S C} {a b : Assignment S C q}

omit [Finite C] in
private theorem collapse_isSome (ν : S ≃. Slot q) (s : S) :
    ((collapse ν).assign s).isSome = (ν s).isSome := by
  change ((ν s).map Sigma.fst).isSome = (ν s).isSome
  cases ν s <;> rfl

/-- The stable assignments match exactly the same students,
    without requiring lists to be complete. -/
theorem isSome_assign_iff_of_stable (ha : IsStable sp cp a) (hb : IsStable sp cp b) (s : S) :
    (a.assign s).isSome ↔ (b.assign s).isSome := by
  have h := isSome_iff_of_isStableSingle ((stable_lift_iff sp cp a).2 ha)
    ((stable_lift_iff sp cp b).2 hb) s
  simpa only [← collapse_isSome, collapse_lift] using h

/-- Stable assignments fill equally many seats at each college, including those with quota zero. -/
theorem roster_card_eq_of_stable (ha : IsStable sp cp a) (hb : IsStable sp cp b) (c : C) :
    (roster a.assign c).card = (roster b.assign c).card := by
  have h₁ := (stable_lift_iff sp cp a).2 ha
  have h₂ := (stable_lift_iff sp cp b).2 hb
  have cutoff (i : Fin (q c)) : i.val < (roster a.assign c).card ↔
      i.val < (roster b.assign c).card := by
    have e := (occupied_iff_lt_roster_card h₁ c i).symm.trans
      ((isSome_symm_iff_of_isStableSingle h₁ h₂ ⟨c,i⟩).trans (occupied_iff_lt_roster_card h₂ c i))
    simpa only [collapse_lift] using e
  have ba := a.capacity c
  have bb := b.capacity c
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact (Nat.lt_irrefl _) ((cutoff ⟨_,lt_of_lt_of_le h bb⟩).mpr h)
  · exact (Nat.lt_irrefl _) ((cutoff ⟨_,lt_of_lt_of_le h ba⟩).mp h)

/-- There exists a stable assignment that each student weakly prefers to every other stable
assignment in their original college order. Resident-proposing DA provides a witness. -/
theorem exists_studentOptimal_stable (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    ∃ u : Assignment S C q, IsStable sp cp u ∧ ∀ v : Assignment S C q, IsStable sp cp v →
      ∀ s, ¬ (sp s).lt (v.assign s) (u.assign s) := by
  exact ⟨residentDA q sp cp, residentDA_stable q sp cp, residentDA_optimal q sp cp⟩

private theorem optimal_roster_eq_of_slack {u : Assignment S C q}
    (hu : IsStable sp cp u) (opt : ∀ v : Assignment S C q, IsStable sp cp v → ∀ s, ¬ (sp s).lt
        (v.assign s) (u.assign s))
    (ha : IsStable sp cp a) {c : C} (slack : (roster a.assign c).card < q c) :
    roster u.assign c = roster a.assign c := by
  apply Finset.eq_of_subset_of_card_le _ (roster_card_eq_of_stable hu ha c).ge
  intro s hs
  have hu' := mem_roster.mp hs
  by_contra hn
  have ne : some c ≠ a.assign s := fun e => hn (mem_roster.mpr e.symm)
  have better := ((sp s).total ne).resolve_right (by simpa only [hu'] using opt a ha s)
  have accepts := ((cp c).total (Option.some_ne_none s)).resolve_right (hu.2.1 s c hu')
  exact ha.2.2 s c ⟨better, Or.inl ⟨slack, accepts⟩⟩

/-- If a college is below quota at one stable assignment, its entire roster (not only its
cardinality) is invariant over stable assignments. A full college need not have this property. -/
theorem roster_eq_of_stable_of_lt (ha : IsStable sp cp a) (hb : IsStable sp cp b) {c : C}
    (slack : (roster a.assign c).card < q c) : roster a.assign c = roster b.assign c := by
  obtain ⟨u, hu, opt⟩ := exists_studentOptimal_stable q sp cp
  exact (optimal_roster_eq_of_slack hu opt ha slack).symm.trans
    (optimal_roster_eq_of_slack hu opt hb (by rwa [← roster_card_eq_of_stable ha hb c]))

/-- **Roth's rural hospitals theorem.** In a many-to-one Hospitals–Residents market,
resident-proposing deferred acceptance produces a stable assignment that every resident weakly
prefers to every stable assignment, and across any two stable assignments the same residents
are matched, every hospital is assigned the same number of residents, and every hospital that
does not fill its quota is assigned exactly the same set of residents.

By the second conclusion a hospital below quota at one stable assignment is below quota at
both, so the third is symmetric in the two assignments. The parts are
`residentDA_stable`, `residentDA_optimal`, `isSome_assign_iff_of_stable`,
`roster_card_eq_of_stable` and `roster_eq_of_stable_of_lt`; this theorem is the whole
statement in one place.

Source: [A. E. Roth, *On the Allocation of Residents to Rural Hospitals: A General Property of
Two-Sided Matching Markets* (the Theorem and Lemma 1, p. 426)][roth1986rural], whose Lemma 1
Roth credits to his 1984 Journal of Political Economy paper with an independent proof by Gale
and Sotomayor (1985); the deferred-acceptance half is the algorithm of D. Gale and
L. S. Shapley, *College Admissions and the Stability of Marriage*, The American Mathematical
Monthly 69(1) (1962), 9–15. -/
theorem rural_hospitals (q : C → ℕ) (sp : MPrefsSingle S C) (cp : WPrefsSingle S C) :
    (IsStable sp cp (residentDA q sp cp) ∧
        ∀ v : Assignment S C q, IsStable sp cp v →
          ∀ s, ¬ (sp s).lt (v.assign s) ((residentDA q sp cp).assign s)) ∧
      ∀ a b : Assignment S C q, IsStable sp cp a → IsStable sp cp b →
        (∀ s, (a.assign s).isSome ↔ (b.assign s).isSome) ∧
          (∀ c, (roster a.assign c).card = (roster b.assign c).card) ∧
          ∀ c, (roster a.assign c).card < q c → roster a.assign c = roster b.assign c :=
  ⟨⟨residentDA_stable q sp cp, residentDA_optimal q sp cp⟩, fun _ _ ha hb =>
    ⟨isSome_assign_iff_of_stable ha hb, roster_card_eq_of_stable ha hb,
      fun _ h => roster_eq_of_stable_of_lt ha hb h⟩⟩

end MathlibExt.GameTheory.Matching.CollegeAdmissions
