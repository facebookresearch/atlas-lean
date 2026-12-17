/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstIntervalInfinity
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# A genuine differential at the finite-strip boundary

The actual second-page complex has Z in columns zero and two, for every
integer second coordinate. Its differential `(0,q) → (2,q-1)` is the
identity in the integral coefficient charts. Each pair is exact, so every
later page is zero.

The width-two strip therefore has a nonzero d₂ and is stationary at E₃.
This checks the strict inequality r>width and the unflipped differential
bidegree `(r,1-r)` on native spectral-sequence objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.FiniteFirstIntervalSharpDifferential

abbrev C := ModuleCat.{0} ℤ
abbrev V : C := ModuleCat.of ℤ ℤ

def cell (i : ℤ × ℤ) : C := if i.1 = 0 ∨ i.1 = 2 then V else 0

def cellIso (i : ℤ × ℤ) (hi : i.1 = 0 ∨ i.1 = 2) : cell i ≅ V :=
  eqToIso (by simp only [cell, if_pos hi])

/-- The integral identity is transported through the actual endpoint coefficient charts. -/
def differential (i j : ℤ × ℤ) : cell i ⟶ cell j :=
  if h : i.1 = 0 ∧ j.1 = 2 ∧ i.2 - 1 = j.2 then
    (cellIso i (Or.inl h.1)).hom ≫ (cellIso j (Or.inr h.2.1)).inv
  else 0

/-- The genuine native second-page homological complex. -/
def initialPage : HomologicalComplex C (ComplexShape.up' ((2, -1) : ℤ × ℤ)) where
  X := cell
  d := differential
  shape i j hij := by
    apply dif_neg
    intro h
    apply hij
    apply Prod.ext
    · dsimp
      omega
    · dsimp
      omega
  d_comp_d' i j k hij hjk := by
    by_cases h : i.1 = 0 ∧ j.1 = 2 ∧ i.2 - 1 = j.2
    · have h' : ¬ (j.1 = 0 ∧ k.1 = 2 ∧ j.2 - 1 = k.2) := by omega
      rw [differential, dif_pos h, differential, dif_neg h', comp_zero]
    · rw [differential, dif_neg h, zero_comp]

/-- The actual differential retains its integral identity in the two endpoint charts. -/
theorem initialPage_d_formula (q q' : ℤ) (hq : q - 1 = q') :
    initialPage.d (0, q) (2, q') =
      (cellIso (0, q) (by simp)).hom ≫ (cellIso (2, q') (by simp)).inv := by
  simp only [initialPage, differential, dif_pos (show (0 : ℤ) = 0 ∧
    (2 : ℤ) = 2 ∧ q - 1 = q' from ⟨rfl, rfl, hq⟩)]

private theorem initialPage_d_isIso (q q' : ℤ) (hq : q - 1 = q') :
    IsIso (initialPage.d (0, q) (2, q')) := by
  rw [initialPage_d_formula q q' hq]
  infer_instance

private theorem isZero_homology_of_invertible_outgoing
    (K : HomologicalComplex C (ComplexShape.up' ((2, -1) : ℤ × ℤ)))
    (i : ℤ × ℤ) [IsIso (K.sc i).g] : IsZero (K.homology i) := by
  apply ((K.sc i).exact_iff_isZero_homology).mp
  apply ((K.sc i).moduleCat_exact_iff).mpr
  intro x hx
  have hx0 : x = 0 := ((ModuleCat.mono_iff_injective (K.sc i).g).mp inferInstance)
    (hx.trans (map_zero (K.sc i).g.hom).symm)
  refine ⟨0, ?_⟩
  change (K.sc i).f.hom 0 = x
  rw [map_zero, hx0]

private theorem isZero_homology_of_invertible_incoming
    (K : HomologicalComplex C (ComplexShape.up' ((2, -1) : ℤ × ℤ)))
    (i : ℤ × ℤ) [IsIso (K.sc i).f] : IsZero (K.homology i) := by
  apply ((K.sc i).exact_iff_isZero_homology).mp
  apply ((K.sc i).moduleCat_exact_iff).mpr
  intro x hx
  exact ((ModuleCat.epi_iff_surjective (K.sc i).f).mp inferInstance) x

/-- Every actual endpoint pair is exact; the second-page homology is zero everywhere. -/
theorem initialPage_homology_isZero (i : ℤ × ℤ) : IsZero (initialPage.homology i) := by
  rcases i with ⟨p, q⟩
  by_cases hp : p = 0
  · subst p
    have hij : (ComplexShape.up' ((2, -1) : ℤ × ℤ)).Rel (0, q) (2, q - 1) := by
      apply Prod.ext <;> dsimp <;> omega
    letI : IsIso (initialPage.sc (0, q)).g := by
      change IsIso (initialPage.dFrom (0, q))
      rw [initialPage.dFrom_eq hij]
      letI := initialPage_d_isIso q (q - 1) rfl
      infer_instance
    exact isZero_homology_of_invertible_outgoing initialPage (0, q)
  · by_cases hp' : p = 2
    · subst p
      have hij : (ComplexShape.up' ((2, -1) : ℤ × ℤ)).Rel (0, q + 1) (2, q) := by
        apply Prod.ext <;> dsimp <;> omega
      letI : IsIso (initialPage.sc (2, q)).f := by
        change IsIso (initialPage.dTo (2, q))
        rw [initialPage.dTo_eq hij]
        letI := initialPage_d_isIso (q + 1) q (by omega)
        infer_instance
      exact isZero_homology_of_invertible_incoming initialPage (2, q)
    · apply ShortComplex.isZero_homology_of_isZero_X₂
      have h : ¬ (p = 0 ∨ p = 2) := not_or.mpr ⟨hp, hp'⟩
      change IsZero (cell (p, q))
      simp only [cell, if_neg h]
      exact isZero_zero C

/-- The genuine page complex at each integer page, retaining the page-two differential. -/
def page (r : ℤ) : HomologicalComplex C (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) :=
  if h : r = 2 then by subst r; exact initialPage else 0

@[simp]
theorem page_two : page 2 = initialPage := by simp only [page, dif_pos rfl]

theorem page_other (r : ℤ) (hr : r ≠ 2) : page r = 0 := by
  simp only [page, dif_neg hr]

private theorem page_homology_isZero (r : ℤ) (hr : 2 ≤ r) (i : ℤ × ℤ) :
    IsZero ((page r).homology i) := by
  by_cases h : r = 2
  · subst r
    simpa only [page_two] using initialPage_homology_isZero i
  · apply ShortComplex.isZero_homology_of_isZero_X₂
    rw [page_other r h]
    change IsZero (0 : C)
    exact isZero_zero C

/-- Native successor homology isomorphisms make this an actual spectral sequence. -/
def sequence : E₂CohomologicalSpectralSequence C where
  page r hr := page r
  iso r s i hrs hr := by
    have hs : s ≠ 2 := by omega
    have hs0 : (page s).X i = (0 : C) := by
      rw [page_other s hs]
      rfl
    exact (page_homology_isZero r hr i).isoZero ≪≫ (eqToIso hs0).symm

/-- The actual starting page has first-coordinate support [0,2]. -/
theorem finite_first_interval : sequence.FirstIntervalSupported 2 0 2 le_rfl := by
  intro p q hp
  change IsZero ((page 2).X (p, q))
  rw [page_two]
  have h : ¬ (p = 0 ∨ p = 2) := by omega
  change IsZero (cell (p, q))
  rw [cell, if_neg h]
  exact isZero_zero C

/-- The literal d₂ has bidegree (2,-1) and value one on the integral coefficient one. -/
theorem differential_two_value (q : ℤ) :
    (cellIso (2, q - 1) (by simp)).hom.hom
      (((sequence.page 2).d (0, q) (2, q - 1)).hom
        ((cellIso (0, q) (by simp)).inv.hom (1 : ℤ))) = 1 := by
  change (cellIso (2, q - 1) (by simp)).hom.hom
    ((initialPage.d (0, q) (2, q - 1)).hom
      ((cellIso (0, q) (by simp)).inv.hom (1 : ℤ))) = 1
  rw [initialPage_d_formula q (q - 1) rfl]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

/-- The width-two boundary supports a genuinely nonzero differential on page two. -/
theorem differential_two_nonzero (q : ℤ) :
    (sequence.page 2).d (0, q) (2, q - 1) ≠ 0 := by
  intro h
  have hv := differential_two_value q
  rw [h] at hv
  change (cellIso (2, q - 1) (by simp)).hom.hom 0 = 1 at hv
  rw [map_zero] at hv
  exact zero_ne_one hv

/-- The general strip bound earns all the actual stationary page comparisons from E₃. -/
def stationaryPageIso (r : ℤ) (hr : 3 ≤ r) (p q : ℤ) :
    (sequence.page 3).X (p, q) ≅ (sequence.page r (by omega)).X (p, q) :=
  sequence.firstIntervalPageIso 0 2 finite_first_interval 3 (by omega) (by omega) r hr (p, q)

/-- The general bound reads the actual initial-page infinity quotient as the zero E₃ page. -/
def infinityPageThreeIso (p q : ℤ) : SpectralSequence.initialPageInfinity sequence (p, q) ≅
    (sequence.page 3).X (p, q) :=
  sequence.firstIntervalInfinityIsoAt 0 2 finite_first_interval (p, q) 3 (by omega) (by omega)

theorem initial_infinity_isZero (p q : ℤ) :
    IsZero (SpectralSequence.initialPageInfinity sequence (p, q)) := by
  have hz : IsZero ((sequence.page 3).X (p, q)) := by
    change IsZero ((page 3).X (p, q))
    rw [page_other 3 (by decide)]
    change IsZero (0 : C)
    exact isZero_zero C
  exact hz.of_iso (infinityPageThreeIso p q)

end MathlibExtTest.FiniteFirstIntervalSharpDifferential
