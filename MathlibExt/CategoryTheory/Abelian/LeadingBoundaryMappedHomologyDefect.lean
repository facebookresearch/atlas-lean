/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientDefectNaturality
public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryComparisonCoefficients

/-!
# Actual mapped homology of the leading-boundary presentation

Let \(S=(f,\alpha)\) be exact and let \(b:W\to S.X_2\), \(j:S.X_2\to H\)
satisfy \(j\circ b=0\). The actual leading-boundary complex has arrows
\(\beta=q_\alpha\circ b\) and the leading-image grade comparison \(\lambda\).
Its native kernel lift is the original boundary projection
\(p_\beta:W\to\ker\lambda\).

If a zero-preserving coefficient functor \(F\) preserves the individual kernel
of \(\lambda\), the actual mapped homology is
\(\operatorname{coker}(F p_\beta)\). Thus mapped exactness tests preservation
of this original epic projection when the full-object boundary pair is exact.
The comparison is natural in coefficients and in the original boundary and
full-object maps, using the same leading-boundary complexes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The actual mapped leading-boundary homology is the projected-boundary cokernel.**
Let \(S\) be exact, \(j\circ b=0\), and let zero-preserving \(F:C\to D\)
preserve the individual kernel of the original \(\lambda\). The native
comparison gives
\(H(F(\beta,\lambda))\cong\operatorname{coker}(F p_\beta)\).

Source: derived here. -/
def leadingMappedBoundaryHomologyDefectIso (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F] :
    ((leadingImageBoundarySequence S hS b j hb).map F).homology ≅
      cokernel (F.map (leadingBoundaryKernelProjection S hS b j hb)) :=
  ShortComplex.mappedHomologyCokernelDefectIso (leadingImageBoundarySequence S hS b j hb) F

/-- **Mapped leading-boundary exactness tests the original kernel projection.**
Under the individual-kernel preservation hypothesis, the same actual
leading-boundary complex becomes exact precisely when \(F p_\beta\) is epic.
For exact \((b,j)\), the original \(p_\beta\) is the actual epic boundary map.

Source: derived here. -/
theorem leadingMappedBoundary_exact_iff_epi_projection (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F] :
    ((leadingImageBoundarySequence S hS b j hb).map F).Exact ↔
      Epi (F.map (leadingBoundaryKernelProjection S hS b j hb)) :=
  ShortComplex.mapped_exact_iff_epi_sourceLift (leadingImageBoundarySequence S hS b j hb) F

/-- **The actual coefficient transformation maps the projected-boundary cokernel.**
For the original \(S,b,j\), zero-preserving \(F,G\), and \(\tau:F\to G\),
the naturality square of \(p_\beta\) gives
\(\operatorname{coker}(F p_\beta)\to\operatorname{coker}(G p_\beta)\).

Source: derived here. -/
def leadingProjectedBoundaryCoefficientMap (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel (F.map (leadingBoundaryKernelProjection S hS b j hb)) ⟶
      cokernel (G.map (leadingBoundaryKernelProjection S hS b j hb)) :=
  ShortComplex.leftDefectCoefficientMap (leadingImageBoundarySequence S hS b j hb) F G τ

/-- **The actual leading-boundary homology defect is coefficient-natural.**
If \(F,G\) preserve the individual kernel of the same \(\lambda\), the native
homology map of the original coefficient square commutes with the two
comparisons to the actual projected-boundary cokernels.

Source: derived here. -/
theorem leadingMappedBoundaryHomologyDefectIso_coefficient_naturality
    (S : ShortComplex C) (hS : S.Exact) {W H : C}
    (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) G] :
    ShortComplex.homologyMap ((leadingImageBoundarySequence S hS b j hb).mapNatTrans τ) ≫
        (leadingMappedBoundaryHomologyDefectIso S hS b j hb G).hom =
      (leadingMappedBoundaryHomologyDefectIso S hS b j hb F).hom ≫
        leadingProjectedBoundaryCoefficientMap S hS b j hb F G τ :=
  ShortComplex.mappedHomologyCokernelDefectIso_hom_naturality
    (leadingImageBoundarySequence S hS b j hb) F G τ

/-- **The original input squares map the actual leading-boundary complexes.**
Let \(\phi:S\to T\), \(u:W\to W'\), \(w:H\to H'\) satisfy the original
boundary and full-object squares. The actual complex map has components
\((u,L_\phi,G_\phi)\), with the original boundary and leading-grade identities.

Source: derived here. -/
def leadingBoundarySequenceMap {S T : ShortComplex C} (hS : S.Exact) (hT : T.Exact)
    (φ : S ⟶ T) {W W' H H' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hbu : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (hb : b ≫ j = 0) (hb' : b' ≫ j' = 0) :
    leadingImageBoundarySequence S hS b j hb ⟶ leadingImageBoundarySequence T hT b' j' hb' where
  τ₁ := u
  τ₂ := leadingImageTransport φ
  τ₃ := imageFiltrationGradeTransport φ j j' w hj
  comm₁₂ := (leadingImageBoundaryArrow_transport φ b b' u hbu).symm
  comm₂₃ := (leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT).symm

/-- **Original input maps give the projected-boundary cokernel transport.**
For the original leading-boundary complex map \((u,L_\phi,G_\phi)\), a
zero-preserving \(F\) gives the actual cokernel map of the mapped original
kernel lifts. Under kernel preservation these are the two homology-defect models.

Source: derived here. -/
def leadingProjectedBoundarySourceMap {S T : ShortComplex C} (hS : S.Exact) (hT : T.Exact)
    (φ : S ⟶ T) {W W' H H' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hbu : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (hb : b ≫ j = 0) (hb' : b' ≫ j' = 0)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel (F.map (leadingBoundaryKernelProjection S hS b j hb)) ⟶
      cokernel (F.map (leadingBoundaryKernelProjection T hT b' j' hb')) :=
  ShortComplex.leftDefectSourceMap
    (leadingBoundarySequenceMap hS hT φ b b' u hbu j j' w hj hb hb') F

/-- **The actual leading-boundary homology defect is source-natural.**
Under individual preservation of the two original leading kernels, the
native homology map of \(F(u,L_\phi,G_\phi)\) commutes with the two comparisons
to projected-boundary cokernels. All original input squares are retained.

Source: derived here. -/
theorem leadingMappedBoundaryHomologyDefectIso_source_naturality
    {S T : ShortComplex C} (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T)
    {W W' H H' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hbu : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (hb : b ≫ j = 0) (hb' : b' ≫ j' = 0)
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade T hT j') 0) F] :
    ShortComplex.homologyMap ((F.mapShortComplex).map
        (leadingBoundarySequenceMap hS hT φ b b' u hbu j j' w hj hb hb')) ≫
        (leadingMappedBoundaryHomologyDefectIso T hT b' j' hb' F).hom =
      (leadingMappedBoundaryHomologyDefectIso S hS b j hb F).hom ≫
        leadingProjectedBoundarySourceMap hS hT φ b b' u hbu j j' w hj hb hb' F :=
  ShortComplex.mappedHomologyCokernelDefectIso_source_hom_naturality
    (leadingBoundarySequenceMap hS hT φ b b' u hbu j j' w hj hb hb') F

end CategoryTheory
