/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetTransformation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# A noninvertible target transformation on every full spectral page

Every page is the integer cochain complex with one copy of ℤ in every
integer degree and zero differential. Its native cycle and homology maps
give the actual successor isomorphisms. Multiplication by two is a natural
endomorphism of the identity target functor and acts by multiplication by
two on every term of every page.

The transformed full morphism satisfies all native successor equations.
It is noninvertible on every page, including page two, and is therefore a
noninvertible morphism of spectral sequences. Every page term is nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.SpectralSequence.NoninvertibleTargetTransformation

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shapes : ℤ → ComplexShape ℤ := fun _ => .up ℤ

private def integerPage : CochainComplex C ℤ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [zero_comp]

private def integerPageHomologyIso (i : ℤ) : integerPage.homology i ≅ Z :=
  (integerPage.isoHomologyπ _ i rfl rfl).symm ≪≫ integerPage.iCyclesIso i _ rfl rfl

private def integerSequence : CategoryTheory.SpectralSequence C shapes 0 where
  page _ _ := integerPage
  iso _ _ i _ _ := integerPageHomologyIso i

private def twice : 𝟭 C ⟶ 𝟭 C := (2 : ℕ) • 𝟙 (𝟭 C)

private def fullMap :
    (𝟭 C).mapSpectralSequence integerSequence ⟶ (𝟭 C).mapSpectralSequence integerSequence :=
  (twice.mapSpectralSequence shapes 0).app integerSequence

private theorem page_term_nonzero (r : ℤ) (hr : 0 ≤ r) (i : ℤ) :
    ¬ IsZero ((integerSequence.page r hr).X i) := by
  change ¬ IsZero Z
  intro h
  letI : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (Subsingleton.elim _ _)

private theorem fullMap_hom_f (r : ℤ) (hr : 0 ≤ r) (i : ℤ) :
    (fullMap.hom r hr).f i = (2 : ℕ) • 𝟙 Z := rfl

private theorem fullMap_hom_f_apply (r : ℤ) (hr : 0 ≤ r) (i : ℤ) (x : ℤ) :
    (fullMap.hom r hr).f i x = x + x := by
  rw [fullMap_hom_f]
  change ((2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = x + x
  simp only [LinearMap.smul_apply, LinearMap.id_apply, two_nsmul]

private theorem twice_not_epi : ¬ Epi ((2 : ℕ) • (𝟙 Z)) := by
  intro h
  have hs := (ModuleCat.epi_iff_surjective ((2 : ℕ) • (𝟙 Z))).mp h
  obtain ⟨x, hx⟩ := hs (1 : ℤ)
  change ((2 : ℕ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = 1 at hx
  have hx' : x + x = 1 := by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, two_nsmul] using hx
  lia

private theorem twice_not_isIso : ¬ IsIso ((2 : ℕ) • (𝟙 Z)) := by
  intro h
  letI := h
  exact twice_not_epi inferInstance

private theorem target_transformation_not_isIso : ¬ IsIso twice := by
  intro h
  letI := h
  exact twice_not_isIso (inferInstanceAs (IsIso (twice.app Z)))

private theorem fullMap_term_not_isIso (r : ℤ) (hr : 0 ≤ r) (i : ℤ) :
    ¬ IsIso ((fullMap.hom r hr).f i) := by
  rw [fullMap_hom_f]
  exact twice_not_isIso

private theorem fullMap_page_not_isIso (r : ℤ) (hr : 0 ≤ r) :
    ¬ IsIso (fullMap.hom r hr) := by
  intro h
  letI := h
  exact fullMap_term_not_isIso r hr 0
    (inferInstanceAs (IsIso ((HomologicalComplex.eval C (.up ℤ) 0).map (fullMap.hom r hr))))

private theorem fullMap_successor (r r' : ℤ) (i : ℤ)
    (hrr' : r + 1 = r') (hr : 0 ≤ r) :
    homologyMap (fullMap.hom r hr) i ≫
        (((𝟭 C).mapSpectralSequence integerSequence).iso r r' i hrr' hr).hom =
      (((𝟭 C).mapSpectralSequence integerSequence).iso r r' i hrr' hr).hom ≫
        (fullMap.hom r' (by lia)).f i :=
  fullMap.comm r r' i hrr' hr

private theorem fullMap_not_isIso : ¬ IsIso fullMap := by
  intro h
  letI := h
  exact fullMap_page_not_isIso 2 (by decide)
    (inferInstanceAs (IsIso ((CategoryTheory.SpectralSequence.pageFunctor C shapes 0 2
      (by decide)).map fullMap)))

end MathlibExtTest.SpectralSequence.NoninvertibleTargetTransformation
