/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCanonicalInfinity
public import MathlibExt.CategoryTheory.Filtration.ZeroSourceGradedPiece
import Mathlib.Tactic

/-!
# Edge maps of the original Postnikov infinity filtration

At the first supported row, the genuine infinity term is the first image
term and embeds in ordinary right-derived cohomology. In the zero first
column, the full upper image gives an epimorphism from ordinary cohomology
to infinity. At their corner the two maps are inverse isomorphisms. Every
map retains the original image inclusion or cokernel projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- **First supported infinity row.** If $X$ starts in degree $a$, then
$E_\infty^{p,a}$ is the original truncation image at $a+1$.

Source: derived here. -/
def nativeRightDerivedPostnikovFirstRowInfinityIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, a) ≅
      (F.nativeRightDerivedPostnikovFilteredObject X (p + a)).filtration.obj (a + 1) :=
  F.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p a hp le_rfl ≪≫
    FilteredObject.zeroSourceGradedPieceIso (homOfLE (show a ≤ a + 1 by omega))
      (F.nativeRightDerivedPostnikovFilteredObject X (p + a))
      (F.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)

/-- **First-row edge into ordinary cohomology.** Compose the earned infinity
Iso with the original image inclusion into $H^{p+a}(R^+F(X))$.

Source: derived here. -/
def nativeRightDerivedPostnikovFirstRowEdge
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, a) ⟶
      (DerivedCategory.Plus.homologyFunctor D (p + a)).obj
        (F.rightDerivedFunctorPlus.obj X) :=
  (F.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom ≫
    (F.nativeRightDerivedPostnikovFilteredObject X (p + a)).filtration.ι.app (a + 1)

/-- **Monic first-row edge.** The edge is an isomorphism followed by the
original monic image inclusion.

Source: derived here. -/
instance nativeRightDerivedPostnikovFirstRowEdge_mono
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    Mono (F.nativeRightDerivedPostnikovFirstRowEdge X a p hp) := by
  unfold nativeRightDerivedPostnikovFirstRowEdge
  infer_instance

/-- **First-row reader characteristic.** The original quotient reader
followed by the edge is exactly the original image inclusion.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFirstRowReader_edge
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    F.nativeRightDerivedPostnikovCanonicalInfinityReader X a p a hp le_rfl ≫
        F.nativeRightDerivedPostnikovFirstRowEdge X a p hp =
      (F.nativeRightDerivedPostnikovFilteredObject X (p + a)).filtration.ι.app (a + 1) := by
  let Z := F.nativeRightDerivedPostnikovFilteredObject X (p + a)
  let e := F.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p a hp le_rfl
  let e₀ := FilteredObject.zeroSourceGradedPieceIso
    (homOfLE (show a ≤ a + 1 by omega)) Z
    (F.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)
  calc
    _ = ((F.nativeRightDerivedPostnikovCanonicalInfinityReader X a p a hp le_rfl ≫
          e.hom) ≫ e₀.hom) ≫ Z.filtration.ι.app (a + 1) := by
      simp only [nativeRightDerivedPostnikovFirstRowEdge,
        nativeRightDerivedPostnikovFirstRowInfinityIso, e, e₀, Z,
        Iso.trans_hom, Category.assoc]
    _ = (cokernel.π (Z.filtration.diagram.map
          (homOfLE (show a ≤ a + 1 by omega))) ≫ e₀.hom) ≫
        Z.filtration.ι.app (a + 1) := by
      rw [nativeRightDerivedPostnikovCanonicalInfinityReader_grade]
    _ = _ := by
      rw [FilteredObject.zeroSourceGradedPieceIso_π, Category.id_comp]

/-- **Zero-column upper image Iso.** The cutoff $q+1$ is above total degree
$q$, so its original image inclusion is invertible.

Source: derived here. -/
def nativeRightDerivedPostnikovZeroColumnUpperIso
    (X : DerivedCategory.Plus C) (q : ℤ) :
    (F.nativeRightDerivedPostnikovFilteredObject X q).filtration.obj (q + 1) ≅
      (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj X) :=
  F.nativeRightDerivedPostnikovFilteredObjectFullIso X q (q + 1) (by omega)

/-- **Zero-column quotient reader.** Normalize the total degree $0+q=q$
while retaining the original canonical quotient map to $E_infty^{0,q}$.

Source: derived here. -/
def nativeRightDerivedPostnikovZeroColumnInfinityReader
    (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    (F.nativeRightDerivedPostnikovFilteredObject X q).filtration.obj (q + 1) ⟶
      nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (0, q) := by
  simpa only [zero_add] using
    F.nativeRightDerivedPostnikovCanonicalInfinityReader X a 0 q le_rfl hq

/-- **Epimorphic zero-column reader.** The normalized map retains the
original canonical quotient epimorphism.

Source: derived here. -/
instance nativeRightDerivedPostnikovZeroColumnInfinityReader_epi
    (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    Epi (F.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq) := by
  have h : Epi (F.nativeRightDerivedPostnikovCanonicalInfinityReader X a 0 q le_rfl hq) :=
    inferInstance
  simpa only [nativeRightDerivedPostnikovZeroColumnInfinityReader, zero_add] using h

/-- **Zero-column edge from ordinary cohomology.** Use the inverse full
image inclusion and the original quotient reader to $E_infty^{0,q}$.

Source: derived here. -/
def nativeRightDerivedPostnikovZeroColumnEdge
    (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj X) ⟶
      nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (0, q) :=
  (F.nativeRightDerivedPostnikovZeroColumnUpperIso X q).inv ≫
    F.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq

/-- **Epimorphic zero-column edge.** The inverse upper inclusion is an
isomorphism and the original infinity reader is a quotient epimorphism.

Source: derived here. -/
instance nativeRightDerivedPostnikovZeroColumnEdge_epi
    (X : DerivedCategory.Plus C) (a q : ℤ) [X.IsGE a] (hq : a ≤ q) :
    Epi (F.nativeRightDerivedPostnikovZeroColumnEdge X a q hq) := by
  unfold nativeRightDerivedPostnikovZeroColumnEdge
  infer_instance

/-- **Corner infinity is ordinary lowest cohomology.** At $(0,a)$ the lower
image is zero and the upper image is full, giving $E_infty^{0,a}cong H^a(R^+F(X))$.

Source: derived here. -/
def nativeRightDerivedPostnikovCornerInfinityIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (0, a) ≅
      (DerivedCategory.Plus.homologyFunctor D a).obj (F.rightDerivedFunctorPlus.obj X) := by
  have e : nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (0, a) ≅
      (F.nativeRightDerivedPostnikovFilteredObject X a).filtration.obj (a + 1) := by
    simpa only [zero_add] using F.nativeRightDerivedPostnikovFirstRowInfinityIso X a 0 le_rfl
  exact e ≪≫ F.nativeRightDerivedPostnikovZeroColumnUpperIso X a

/-- **Corner inverse edge characteristic.** The zero-column edge at the
first supported degree is inverse to the earned corner infinity Iso.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCornerInfinityEdge_hom
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    F.nativeRightDerivedPostnikovZeroColumnEdge X a a le_rfl ≫
        (F.nativeRightDerivedPostnikovCornerInfinityIso X a).hom = 𝟙 _ := by
  let e := F.nativeRightDerivedPostnikovFilteredObjectFullIso X (0 + a) (a + 1)
    (by omega)
  have h := congrArg (fun k => e.inv ≫ k)
    (F.nativeRightDerivedPostnikovFirstRowReader_edge X a 0 le_rfl)
  simpa only [e, zero_add, nativeRightDerivedPostnikovZeroColumnEdge,
    nativeRightDerivedPostnikovZeroColumnInfinityReader,
    nativeRightDerivedPostnikovCornerInfinityIso,
    nativeRightDerivedPostnikovZeroColumnUpperIso,
    nativeRightDerivedPostnikovFirstRowEdge, Iso.trans_hom,
    nativeRightDerivedPostnikovFilteredObjectFullIso, Category.assoc,
    IsIso.inv_hom_id] using h

end CategoryTheory.Functor
