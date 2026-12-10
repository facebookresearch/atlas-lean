/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Diagonal support and the direction of cohomological page differentials

Cohomological page differentials have bidegree `(r, 1-r)`. An upper
bound on the first coordinate in each total degree makes outgoing
differentials vanish eventually. A lower bound makes incoming
differentials vanish eventually. The support may be checked at any
specified page, including page two of a sequence starting at page one.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Vanishing at a specified page propagates to every later page through
the actual successor-page homology isomorphisms. -/
theorem isZero_page_X_of_le {E : SpectralSequence C c r₀} {i : κ} {a r : ℤ}
    (ha : r₀ ≤ a) (har : a ≤ r) (hr : r₀ ≤ r)
    (hzero : IsZero ((E.page a ha).X i)) : IsZero ((E.page r hr).X i) := by
  have step : ∀ (t : ℤ) (ht : r₀ ≤ t),
      IsZero ((E.page t ht).X i) → IsZero ((E.page (t + 1) (by omega)).X i) := by
    intro t ht htzero
    have hhomology : IsZero ((E.page t ht).homology i) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ htzero
    exact hhomology.of_iso (E.iso t (t + 1) i rfl ht).symm
  have main : ∀ (t : ℤ) (hat : a ≤ t),
      ∀ (ht : r₀ ≤ t), IsZero ((E.page t ht).X i) :=
    Int.leInduction (motive := fun t _ =>
        ∀ (ht : r₀ ≤ t), IsZero ((E.page t ht).X i))
      (fun _ => hzero)
      (fun t _ ih _ => step t (by omega) (ih (by omega)))
  exact main r har hr

/-- At page `a`, each total-degree diagonal has an upper bound on its
first coordinate. This is the cohomological bounded-below direction. -/
def HasUpperDiagonalSupportAt (E : CohomologicalSpectralSequence C r₀)
    (a : ℤ) (ha : r₀ ≤ a) : Prop :=
  ∀ n : ℤ, ∃ t : ℤ, ∀ p q : ℤ, p + q = n → t < p →
    IsZero ((E.page a ha).X (p, q))

/-- At page `a`, each total-degree diagonal has a lower bound on its
first coordinate. This is the cohomological bounded-above direction. -/
def HasLowerDiagonalSupportAt (E : CohomologicalSpectralSequence C r₀)
    (a : ℤ) (ha : r₀ ≤ a) : Prop :=
  ∀ n : ℤ, ∃ s : ℤ, ∀ p q : ℤ, p + q = n → p < s →
    IsZero ((E.page a ha).X (p, q))

/-- Upper diagonal support kills actual outgoing cohomological
differentials eventually at each bidegree. -/
theorem exists_outgoing_zero_of_upperDiagonalSupportAt
    (E : CohomologicalSpectralSequence C r₀) (a : ℤ) (ha : r₀ ≤ a)
    (h : HasUpperDiagonalSupportAt E a ha) (pq : ℤ × ℤ) :
    ∃ R : ℤ, a ≤ R ∧ ∀ (r : ℤ) (hr : r₀ ≤ r), R ≤ r →
      ∀ pq' : ℤ × ℤ, (E.page r hr).d pq pq' = 0 := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨t, ht⟩ := h (p + q + 1)
  refine ⟨max a (t - p + 1), le_max_left _ _, ?_⟩
  intro r hr hR pq'
  have har : a ≤ r := (le_max_left a (t - p + 1)).trans hR
  have htr : t - p + 1 ≤ r := (le_max_right a (t - p + 1)).trans hR
  by_cases hRel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, q) pq'
  · obtain ⟨p', q'⟩ := pq'
    have hp : p + r = p' := congrArg Prod.fst hRel
    have hq : q + (1 - r) = q' := congrArg Prod.snd hRel
    have hstart : IsZero ((E.page a ha).X (p', q')) :=
      ht p' q' (by omega) (by omega)
    exact (isZero_page_X_of_le (E := E) (i := (p', q')) ha har hr hstart).eq_zero_of_tgt _
  · exact (E.page r hr).shape _ _ hRel

/-- Lower diagonal support kills actual incoming cohomological
differentials eventually at each bidegree. -/
theorem exists_incoming_zero_of_lowerDiagonalSupportAt
    (E : CohomologicalSpectralSequence C r₀) (a : ℤ) (ha : r₀ ≤ a)
    (h : HasLowerDiagonalSupportAt E a ha) (pq : ℤ × ℤ) :
    ∃ R : ℤ, a ≤ R ∧ ∀ (r : ℤ) (hr : r₀ ≤ r), R ≤ r →
      ∀ pq' : ℤ × ℤ, (E.page r hr).d pq' pq = 0 := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨s, hs⟩ := h (p + q - 1)
  refine ⟨max a (p - s + 1), le_max_left _ _, ?_⟩
  intro r hr hR pq'
  have har : a ≤ r := (le_max_left a (p - s + 1)).trans hR
  have hsr : p - s + 1 ≤ r := (le_max_right a (p - s + 1)).trans hR
  by_cases hRel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq' (p, q)
  · obtain ⟨p', q'⟩ := pq'
    have hp : p' + r = p := congrArg Prod.fst hRel
    have hq : q' + (1 - r) = q := congrArg Prod.snd hRel
    have hstart : IsZero ((E.page a ha).X (p', q')) :=
      hs p' q' (by omega) (by omega)
    exact (isZero_page_X_of_le (E := E) (i := (p', q')) ha har hr hstart).eq_zero_of_src _
  · exact (E.page r hr).shape _ _ hRel

/-- A fixed lower half-plane support at any page gives the incoming
vanishing conclusion, with the same actual page differentials. -/
theorem exists_incoming_zero_of_lowerHalfPlaneAt
    (E : CohomologicalSpectralSequence C r₀) (a : ℤ) (ha : r₀ ≤ a) (s : ℤ)
    (h : ∀ p q : ℤ, p < s → IsZero ((E.page a ha).X (p, q))) (pq : ℤ × ℤ) :
    ∃ R : ℤ, a ≤ R ∧ ∀ (r : ℤ) (hr : r₀ ≤ r), R ≤ r →
      ∀ pq' : ℤ × ℤ, (E.page r hr).d pq' pq = 0 :=
  exists_incoming_zero_of_lowerDiagonalSupportAt E a ha
    (fun _ => ⟨s, fun p q _ hp => h p q hp⟩) pq

/-- A fixed upper half-plane support at any page gives the outgoing
vanishing conclusion, with the same actual page differentials. -/
theorem exists_outgoing_zero_of_upperHalfPlaneAt
    (E : CohomologicalSpectralSequence C r₀) (a : ℤ) (ha : r₀ ≤ a) (t : ℤ)
    (h : ∀ p q : ℤ, t < p → IsZero ((E.page a ha).X (p, q))) (pq : ℤ × ℤ) :
    ∃ R : ℤ, a ≤ R ∧ ∀ (r : ℤ) (hr : r₀ ≤ r), R ≤ r →
      ∀ pq' : ℤ × ℤ, (E.page r hr).d pq pq' = 0 :=
  exists_outgoing_zero_of_upperDiagonalSupportAt E a ha
    (fun _ => ⟨t, fun p q _ hp => h p q hp⟩) pq

end CategoryTheory.SpectralSequence
