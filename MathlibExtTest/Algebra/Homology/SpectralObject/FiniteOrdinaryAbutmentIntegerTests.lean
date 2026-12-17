/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.Algebra.Homology.SpectralObject.OrdinaryHomologyFiltrationNaturality
import Mathlib.Tactic

/-!
# An integer single-complex finite abutment

The finite diagram is the literal inclusion of the zero complex into the
single integer complex. Its full-interval homology and its stable finite
page are the nonzero integer module. Every map and comparison comes from
the original diagram; no abutment or page is supplied as a premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject
open CategoryTheory.SpectralSequence

namespace FiniteOrdinaryAbutmentIntegerTests

/-- **Integer module.** Work in the abelian category of modules over $\mathbb Z$.

Source: derived here. -/
abbrev C := ModuleCat.{0} ℤ

/-- **Integer coefficient object.** The coefficient object is the nonzero module $\mathbb Z$.

Source: derived here. -/
abbrev Z : C := ModuleCat.of ℤ ℤ

/-- **Integer single complex.** The complex has the integer module in cochain degree zero.

Source: derived here. -/
def K : CochainComplex C ℤ := (HomologicalComplex.single C (.up ℤ) 0).obj Z

/-- **Finite zero-to-single diagram.** The two-step diagram is the zero complex followed
by the integer single complex, with its unique zero map.

Source: derived here. -/
def F : Fin 2 ⥤ CochainComplex C ℤ := mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)

/-- **Monomorphic diagram.** Both identity arrows and the zero-source inclusion are monic.

Source: derived here. -/
theorem F_mono {i j : Fin 2} (f : i ⟶ j) : Mono (F.map f) := by
  fin_cases i <;> fin_cases j
  · have h : f = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
    rw [h, Functor.map_id]
    infer_instance
  · change Mono (0 : (0 : CochainComplex C ℤ) ⟶ K)
    infer_instance
  · have h := leOfHom f
    norm_num at h
  · have h : f = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
    rw [h, Functor.map_id]
    infer_instance

/-- **Zero bottom.** The bottom complex is the literal zero complex.

Source: derived here. -/
theorem F_bottom_isZero : IsZero (F.obj (⊥ : Fin 2)) := by
  change IsZero (0 : CochainComplex C ℤ)
  exact isZero_zero _

/-- **The diagram spectral object.** Its interval cohomology and connecting maps are
the native quotient-complex cohomology and interval-sequence boundaries.

Source: derived here. -/
def Y : SpectralObject C (Fin 2) := ofMonicComplexDiagram F F_mono

/-- **Ordinary homology of the single complex.** The degree-zero homology is the integer module.

Source: derived here. -/
def ordinaryHomologyIso : K.homology 0 ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 Z

/-- **Full-interval abutment.** The actual full interval of the quotient spectral object
has degree-zero cohomology canonically isomorphic to $\mathbb Z$.

Source: derived here. -/
def fullAbutmentIso : Y.stableIntervalAbutment 0 ≅ Z :=
  filteredComplexAbutmentIso F F_mono F_bottom_isZero 0 ≪≫ ordinaryHomologyIso

/-- **The integer object is nonzero.** Zero would make the underlying additive group subsingleton.

Source: derived here. -/
theorem Z_not_isZero : ¬ IsZero Z := by
  intro h
  have hs : Subsingleton ℤ := (ModuleCat.isZero_iff_subsingleton (M := Z)).1 h
  have w : (0 : ℤ) = 1 := hs.elim _ _
  norm_num at w

/-- **Nonzero full-interval target.** The actual abutment object is nonzero.

Source: derived here. -/
theorem fullAbutment_not_isZero : ¬ IsZero (Y.stableIntervalAbutment 0) := by
  intro h
  exact Z_not_isZero (h.of_iso fullAbutmentIso.symm)

/-- **Stable single interval.** With the two endpoint cuts, both outside intervals are
identities, so the stable interval is the same full-interval cohomology object.

Source: derived here. -/
def stableSingleIntervalIso :
    Y.stableIntervalObj 0 (show (0 : Fin 2) ≤ 1 from by decide) ≅
      Y.stableIntervalAbutment 0 := by
  change Y.E (𝟙 (0 : Fin 2)) (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))
      (𝟙 (1 : Fin 2)) (-1) 0 1 ≅ _
  exact Y.EIsoH (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))
    (-1) 0 1 (by decide) (by decide)

/-- **Stable finite page.** Every finite-recipe page $r\ge3$ at $(0,0)$ is the nonzero
integer module, through the stable interval and actual abutment comparisons.

Source: derived here. -/
def stablePageIntegerIso (r : ℤ) (hr : 3 ≤ r) :
    ((Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin 1)).page r).X
        (0, (0 : Fin 1)) ≅ Z :=
  Y.finiteStablePageIntervalIso r hr 0 (0 : Fin 1) ≪≫
    stableSingleIntervalIso ≪≫ fullAbutmentIso

/-- **Genuine integer infinity term.** The original infinity term at $(0,0)$
is the nonzero integer module, using the earned stable-page comparison.

Source: derived here. -/
def infinityIntegerIso :
    nativeInfinityPage
      (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin 1))
      (0, (0 : Fin 1)) ≅ Z :=
  Y.finiteInfinityStablePageIso 0 (0 : Fin 1) ≪≫ stablePageIntegerIso 3 (by decide)

/-- **Nonzero genuine infinity.** The actual intersection/supremum infinity
object of the finite diagram does not vanish.

Source: derived here. -/
theorem infinity_not_isZero :
    ¬ IsZero (nativeInfinityPage
      (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin 1))
      (0, (0 : Fin 1))) := by
  intro h
  exact Z_not_isZero (h.of_iso infinityIntegerIso.symm)

/-- **Nonzero stable finite-page class object.** The native page at $(0,0)$ does not vanish.

Source: derived here. -/
theorem stablePage_not_isZero (r : ℤ) (hr : 3 ≤ r) :
    ¬ IsZero (((Y.spectralSequence
        (SpectralObject.coreE₂CohomologicalFin 1)).page r).X (0, (0 : Fin 1))) := by
  intro h
  exact Z_not_isZero (h.of_iso (stablePageIntegerIso r hr).symm)

/-- **Actual ordinary total filtration.** The underlying target is $H^0(K)$ and the
finite image filtration has zero bottom and full top.

Source: derived here. -/
def ordinaryFiltration := filteredComplexOrdinaryHomology F F_mono F_bottom_isZero 0

/-- **A nonidentity coefficient diagram.** Multiplication by two acts at every
complex term; its square with the zero-to-single inclusion commutes by additivity.

Source: derived here. -/
def twiceDiagram : F ⟶ F where
  app i := (2 : ℤ) • 𝟙 (F.obj i)
  naturality i j f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- **Filtered multiplication by two.** The actual coefficient transformation
induces a morphism of the ordinary degree-zero homology filtration.

Source: derived here. -/
def twiceOrdinaryFiltration : ordinaryFiltration ⟶ ordinaryFiltration :=
  filteredComplexOrdinaryHomologyMap F_mono F_mono F_bottom_isZero F_bottom_isZero
    twiceDiagram 0

/-- **Underlying integer coefficient action.** The underlying map of the filtered
coefficient is multiplication by two on the actual ordinary homology $H^0(K)$.

Source: derived here. -/
theorem twiceOrdinaryFiltration_hom :
    twiceOrdinaryFiltration.hom = (2 : ℤ) • 𝟙 (K.homology 0) := by
  change (HomologicalComplex.homologyFunctor C (.up ℤ) 0).map
      ((2 : ℤ) • 𝟙 K) = (2 : ℤ) • 𝟙 (K.homology 0)
  simp

/-- **Coefficient action under the ordinary homology reader.** The canonical
single-complex homology comparison transports that map to multiplication by two
on the integer coefficient object.

Source: derived here. -/
@[reassoc]
theorem twiceOrdinaryFiltration_integer :
    twiceOrdinaryFiltration.hom ≫ ordinaryHomologyIso.hom =
      ordinaryHomologyIso.hom ≫ (2 : ℤ) • 𝟙 Z := by
  rw [twiceOrdinaryFiltration_hom]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- **A nonzero integer map.** Multiplication by two on $\mathbb Z$ is nonzero,
as seen by evaluating it at one.

Source: derived here. -/
theorem twiceZ_ne_zero : (2 : ℤ) • 𝟙 Z ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) h
  norm_num at h1

/-- **Failure of surjectivity.** Multiplication by two on $\mathbb Z$ is not
epimorphic: the integer one has no preimage.

Source: derived here. -/
theorem twiceZ_not_epi : ¬ Epi ((2 : ℤ) • 𝟙 Z) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective ((2 : ℤ) • 𝟙 Z)).1 h (1 : ℤ)
  change (2 : ℤ) * x = 1 at hx
  omega

/-- **Nonzero underlying filtered map.** The coefficient transformation gives
a nonzero ordinary homology map, rather than an identity or zero example.

Source: derived here. -/
theorem twiceOrdinaryFiltration_hom_ne_zero : twiceOrdinaryFiltration.hom ≠ 0 := by
  intro h
  have hz : (2 : ℤ) • 𝟙 Z = 0 := by
    apply (cancel_epi ordinaryHomologyIso.hom).1
    rw [← twiceOrdinaryFiltration_integer, h, zero_comp, comp_zero]
  exact twiceZ_ne_zero hz

/-- **Non-epimorphic underlying filtered map.** The coefficient map preserves
the filtration while failing to be epimorphic on its actual ordinary target.

Source: derived here. -/
theorem twiceOrdinaryFiltration_hom_not_epi : ¬ Epi twiceOrdinaryFiltration.hom := by
  intro h
  letI := h
  letI : Epi (ordinaryHomologyIso.hom ≫ (2 : ℤ) • 𝟙 Z) := by
    rw [← twiceOrdinaryFiltration_integer]
    infer_instance
  exact twiceZ_not_epi (epi_of_epi ordinaryHomologyIso.hom ((2 : ℤ) • 𝟙 Z))

example : ordinaryFiltration.X = K.homology 0 := rfl
example : IsZero (ordinaryFiltration.filtration.obj (0 : Fin 2)) :=
  filteredComplexOrdinaryHomology_bottom_isZero F F_mono F_bottom_isZero 0
example : IsIso (ordinaryFiltration.filtration.ι.app (1 : Fin 2)) :=
  filteredComplexOrdinaryHomology_top_isIso F F_mono F_bottom_isZero 0
example : ¬ IsZero (Y.stableIntervalAbutment 0) := fullAbutment_not_isZero
example : ¬ IsZero (((Y.spectralSequence
    (SpectralObject.coreE₂CohomologicalFin 1)).page 3).X (0, (0 : Fin 1))) :=
  stablePage_not_isZero 3 (by decide)
example : ¬ IsZero (((Y.spectralSequence
    (SpectralObject.coreE₂CohomologicalFin 1)).page 5).X (0, (0 : Fin 1))) :=
  stablePage_not_isZero 5 (by decide)
example : ¬ IsZero (nativeInfinityPage
    (Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin 1))
    (0, (0 : Fin 1))) := infinity_not_isZero
example : twiceOrdinaryFiltration.hom ≠ 0 := twiceOrdinaryFiltration_hom_ne_zero
example : ¬ Epi twiceOrdinaryFiltration.hom := twiceOrdinaryFiltration_hom_not_epi
example : IsColimit (Filtration.fullTopCocone ordinaryFiltration.filtration) :=
  filteredComplexOrdinaryHomologyIsColimit F F_mono F_bottom_isZero 0

end FiniteOrdinaryAbutmentIntegerTests
