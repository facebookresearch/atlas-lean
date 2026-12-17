/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneObstructionFunctor

/-!
# Original-source and coefficient maps of first-derived obstruction sequences

The actual first-derived obstruction sequence has maps from the original
mapped cokernel to \(R^1F(X)\) and then to the original first-derived image.
Original short-complex morphisms and arbitrary transformations of left-exact
additive coefficients give actual maps of these short exact sequences.

The kernel and quotient identifications commute with these original maps.
All connecting squares are the existing native source and coefficient
naturality squares; no comparison map is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **Original source maps induce the actual obstruction-sequence map.**
For original short exact \(S,T\) and \(\phi:S\to T\), the three maps are
the original mapped cokernel map, \(R^1F(\phi_1)\), and the native image map
of \(R^1F(\phi_1),R^1F(\phi_2)\).

Source: derived here. -/
def rightDerivedOneObstructionSequenceMap {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    F.rightDerivedOneObstructionSequence S hS ⟶ F.rightDerivedOneObstructionSequence T hT where
  τ₁ := F.nativeInjectiveCokernelMap φ
  τ₂ := (F.rightDerived 1).map φ.τ₁
  τ₃ := F.rightDerivedOneResidualImageFunctor.map φ
  comm₁₂ := F.nativeInjectiveCokernelComparison_naturality hS hT φ
  comm₂₃ := F.rightDerivedOneResidualImageProjection.naturality φ

/-- **The first-derived kernel map uses the original source square.**
For \(\phi:S\to T\), the first two original components give the native map
\(\ker(R^1F(S.f))\to\ker(R^1F(T.f))\).

Source: derived here. -/
def rightDerivedOneObstructionKernelMap {S T : ShortComplex C} (φ : S ⟶ T) :
    kernel ((F.rightDerived 1).map S.f) ⟶ kernel ((F.rightDerived 1).map T.f) :=
  kernel.map _ _ ((F.rightDerived 1).map φ.τ₁) ((F.rightDerived 1).map φ.τ₂)
    (by rw [← map_comp, ← map_comp, φ.comm₁₂])

private theorem rightDerivedOneObstructionKernelMap_ι {S T : ShortComplex C} (φ : S ⟶ T) :
    F.rightDerivedOneObstructionKernelMap φ ≫ kernel.ι ((F.rightDerived 1).map T.f) =
      kernel.ι ((F.rightDerived 1).map S.f) ≫ (F.rightDerived 1).map φ.τ₁ :=
  kernel.lift_ι _ _ _

/-- **The actual kernel obstruction comparison is source-natural.**
For original short exact \(S,T\), the original mapped-cokernel map and the
native first-derived kernel map commute with the two actual kernel isomorphisms.

Source: derived here. -/
theorem rightDerivedOneObstructionKernelIso_naturality {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    F.nativeInjectiveCokernelMap φ ≫ (F.rightDerivedOneObstructionKernelIso T hT).hom =
      (F.rightDerivedOneObstructionKernelIso S hS).hom ≫
        F.rightDerivedOneObstructionKernelMap φ := by
  apply (cancel_mono (kernel.ι ((F.rightDerived 1).map T.f))).mp
  rw [Category.assoc, rightDerivedOneObstructionKernelIso_ι,
    nativeInjectiveCokernelComparison_naturality, Category.assoc,
    rightDerivedOneObstructionKernelMap_ι, ← Category.assoc,
    rightDerivedOneObstructionKernelIso_ι]

/-- **The actual obstruction quotient map is induced by the original sequence map.**
For original short exact \(S,T\) and \(\phi:S\to T\), its first two
obstruction-sequence components induce the native map of cokernels of the
original obstruction inclusions.

Source: derived here. -/
def rightDerivedOneObstructionQuotientMap {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    cokernel (F.rightDerivedOneObstructionInclusion S hS) ⟶
      cokernel (F.rightDerivedOneObstructionInclusion T hT) :=
  cokernel.map _ _ (F.nativeInjectiveCokernelMap φ) ((F.rightDerived 1).map φ.τ₁)
    (F.nativeInjectiveCokernelComparison_naturality hS hT φ).symm

/-- **The actual quotient comparison is source-natural.** For original
short exact \(S,T\), the native cokernel map of the original obstruction
square and the actual residual-image map commute with the quotient isomorphisms.

Source: derived here. -/
theorem rightDerivedOneObstructionQuotientIso_naturality {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    (F.rightDerivedOneObstructionQuotientIso S hS).hom ≫
        F.rightDerivedOneResidualImageFunctor.map φ =
      F.rightDerivedOneObstructionQuotientMap hS hT φ ≫
        (F.rightDerivedOneObstructionQuotientIso T hT).hom := by
  apply (cancel_epi (cokernel.π (F.rightDerivedOneObstructionInclusion S hS))).mp
  rw [← Category.assoc, rightDerivedOneObstructionQuotientIso_projection,
    ← F.rightDerivedOneResidualImageProjection.naturality φ]
  change (F.rightDerived 1).map φ.τ₁ ≫ factorThruImage ((F.rightDerived 1).map T.f) =
    (cokernel.π (F.rightDerivedOneObstructionInclusion S hS) ≫
      cokernel.map _ _ (F.nativeInjectiveCokernelMap φ) ((F.rightDerived 1).map φ.τ₁) _) ≫
      (F.rightDerivedOneObstructionQuotientIso T hT).hom
  rw [cokernel.π_desc, Category.assoc, rightDerivedOneObstructionQuotientIso_projection]

variable {F}
variable {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

def coefficientFirstDerivedArrow (α : F ⟶ G) (S : ShortComplex C) :
    Arrow.mk ((F.rightDerived 1).map S.f) ⟶ Arrow.mk ((G.rightDerived 1).map S.f) :=
  Arrow.homMk ((NatTrans.rightDerived α 1).app S.X₁)
    ((NatTrans.rightDerived α 1).app S.X₂)
    ((NatTrans.rightDerived α 1).naturality S.f).symm

/-- **An arbitrary coefficient transformation maps the residual first-derived image.**
For left-exact additive \(F,G\), \(\alpha:F\to G\), and original \(S\),
the actual degree-one coefficient components induce the native image map
\(\operatorname{im}(R^1F(f))\to\operatorname{im}(R^1G(f))\).

Source: derived here. -/
def rightDerivedOneObstructionImageCoefficient (α : F ⟶ G) (S : ShortComplex C) :
    image ((F.rightDerived 1).map S.f) ⟶ image ((G.rightDerived 1).map S.f) :=
  image.map (coefficientFirstDerivedArrow α S)

/-- **The residual-image coefficient map retains the original degree-one components.**
For the same \(\alpha,S\), the image map sends \(q_{R^1F(f)}\) to
\(q_{R^1G(f)}\circ R^1\alpha_X\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedOneObstructionImageCoefficient_projection
    (α : F ⟶ G) (S : ShortComplex C) :
    factorThruImage ((F.rightDerived 1).map S.f) ≫
        rightDerivedOneObstructionImageCoefficient α S =
      (NatTrans.rightDerived α 1).app S.X₁ ≫
        factorThruImage ((G.rightDerived 1).map S.f) :=
  image.factor_map _

/-- **An arbitrary coefficient transformation maps the actual obstruction sequence.**
For original short exact \(S\), the components are the original coefficient
cokernel map, \(R^1\alpha_X\), and the native first-derived image coefficient map.
The original connecting naturality supplies the first commuting square.

Source: derived here. -/
def rightDerivedOneObstructionSequenceCoefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) :
    F.rightDerivedOneObstructionSequence S hS ⟶ G.rightDerivedOneObstructionSequence S hS where
  τ₁ := nativeInjectiveCokernelCoefficient α S
  τ₂ := (NatTrans.rightDerived α 1).app S.X₁
  τ₃ := rightDerivedOneObstructionImageCoefficient α S
  comm₁₂ := nativeInjectiveCokernelComparison_coefficient α S hS
  comm₂₃ := (rightDerivedOneObstructionImageCoefficient_projection α S).symm

/-- **The coefficient first-derived kernel map is the original naturality square.**
For \(\alpha:F\to G\), the actual degree-one naturality square of \(f\)
induces \(\ker(R^1F(f))\to\ker(R^1G(f))\).

Source: derived here. -/
def rightDerivedOneObstructionKernelCoefficient (α : F ⟶ G) (S : ShortComplex C) :
    kernel ((F.rightDerived 1).map S.f) ⟶ kernel ((G.rightDerived 1).map S.f) :=
  kernel.map _ _ ((NatTrans.rightDerived α 1).app S.X₁)
    ((NatTrans.rightDerived α 1).app S.X₂) ((NatTrans.rightDerived α 1).naturality S.f)

private theorem rightDerivedOneObstructionKernelCoefficient_ι
    (α : F ⟶ G) (S : ShortComplex C) :
    rightDerivedOneObstructionKernelCoefficient α S ≫ kernel.ι ((G.rightDerived 1).map S.f) =
      kernel.ι ((F.rightDerived 1).map S.f) ≫ (NatTrans.rightDerived α 1).app S.X₁ :=
  kernel.lift_ι _ _ _

/-- **The actual kernel obstruction comparison is coefficient-natural.**
For original short exact \(S\) and arbitrary \(\alpha:F\to G\), the
original coefficient cokernel map and native degree-one kernel map commute
with the two actual obstruction-kernel isomorphisms.

Source: derived here. -/
theorem rightDerivedOneObstructionKernelIso_coefficient_naturality
    (α : F ⟶ G) (S : ShortComplex C) (hS : S.ShortExact) :
    nativeInjectiveCokernelCoefficient α S ≫ (G.rightDerivedOneObstructionKernelIso S hS).hom =
      (F.rightDerivedOneObstructionKernelIso S hS).hom ≫
        rightDerivedOneObstructionKernelCoefficient α S := by
  apply (cancel_mono (kernel.ι ((G.rightDerived 1).map S.f))).mp
  rw [Category.assoc, rightDerivedOneObstructionKernelIso_ι,
    nativeInjectiveCokernelComparison_coefficient, Category.assoc,
    rightDerivedOneObstructionKernelCoefficient_ι, ← Category.assoc,
    rightDerivedOneObstructionKernelIso_ι]

/-- **The actual connecting map has its original coefficient action.**
For original short exact \(S\), the native connecting map and the actual
degree-one coefficient component commute with \(\alpha_Z\).
This gives a witness law on the original \(FZ\), with no choice of derived model.

Source: derived here. -/
theorem rightDerivedOneObstruction_connecting_coefficient
    (α : F ⟶ G) (S : ShortComplex C) (hS : S.ShortExact) :
    F.nativeRightDerivedZeroConnecting S hS ≫ (NatTrans.rightDerived α 1).app S.X₁ =
      α.app S.X₃ ≫ G.nativeRightDerivedZeroConnecting S hS :=
  (nativeRightDerivedZeroConnecting_coefficient α S hS).symm

private def originalFirstDerivedArrow (F : C ⥤ D) [F.Additive]
    {S T : ShortComplex C} (φ : S ⟶ T) :
    Arrow.mk ((F.rightDerived 1).map S.f) ⟶ Arrow.mk ((F.rightDerived 1).map T.f) :=
  Arrow.homMk ((F.rightDerived 1).map φ.τ₁) ((F.rightDerived 1).map φ.τ₂)
    (by rw [← map_comp, ← map_comp, φ.comm₁₂])

private theorem originalFirstDerivedArrow_coefficient_interchange
    (α : F ⟶ G) {S T : ShortComplex C} (φ : S ⟶ T) :
    originalFirstDerivedArrow F φ ≫ coefficientFirstDerivedArrow α T =
      coefficientFirstDerivedArrow α S ≫ originalFirstDerivedArrow G φ := by
  apply Arrow.hom_ext _ _
  · exact (NatTrans.rightDerived α 1).naturality φ.τ₁
  · exact (NatTrans.rightDerived α 1).naturality φ.τ₂

/-- **Original source and coefficient maps commute on the residual image.**
For \(\phi:S\to T\) and \(\alpha:F\to G\), the two maps from
\(\operatorname{im}(R^1F(S.f))\) to \(\operatorname{im}(R^1G(T.f))\) agree.
The original degree-one coefficient naturality squares supply the equality.

Source: derived here. -/
theorem rightDerivedOneObstructionImageCoefficient_source_interchange
    (α : F ⟶ G) {S T : ShortComplex C} (φ : S ⟶ T) :
    F.rightDerivedOneResidualImageFunctor.map φ ≫
        rightDerivedOneObstructionImageCoefficient α T =
      rightDerivedOneObstructionImageCoefficient α S ≫
        G.rightDerivedOneResidualImageFunctor.map φ := by
  change image.map (originalFirstDerivedArrow F φ) ≫
      image.map (coefficientFirstDerivedArrow α T) =
    image.map (coefficientFirstDerivedArrow α S) ≫ image.map (originalFirstDerivedArrow G φ)
  rw [← image.map_comp, ← image.map_comp, originalFirstDerivedArrow_coefficient_interchange]

variable {J : Type*} [Category J]

/-- **The residual-image coefficient components are a natural transformation.**
For an original indexed family \(\Sigma\) and \(\alpha:F\to G\), the actual
first-derived image coefficient maps form \(I_F\Sigma\to I_G\Sigma\).

Source: derived here. -/
def rightDerivedOneIndexedImageCoefficient (α : F ⟶ G) (Σ : J ⥤ ShortComplex C) :
    Σ ⋙ F.rightDerivedOneResidualImageFunctor ⟶ Σ ⋙ G.rightDerivedOneResidualImageFunctor where
  app j := rightDerivedOneObstructionImageCoefficient α (Σ.obj j)
  naturality u := rightDerivedOneObstructionImageCoefficient_source_interchange α (Σ.map u)

/-- **Coefficient transformations map the actual natural short exact sequences.**
For an indexed family of original short exact sequences and arbitrary
\(\alpha:F\to G\), the three natural maps are the original obstruction
cokernel coefficient map, the actual degree-one coefficient component, and
the residual-image coefficient map. Both naturality squares are the existing
original coefficient connecting and image-projection squares.

Source: derived here. -/
def rightDerivedOneObstructionDiagramCoefficient (α : F ⟶ G)
    (Σ : J ⥤ ShortComplex C) (hΣ : ∀ j : J, (Σ.obj j).ShortExact) :
    F.rightDerivedOneObstructionDiagram Σ hΣ ⟶ G.rightDerivedOneObstructionDiagram Σ hΣ where
  τ₁ := whiskerLeft Σ (rightDerivedOneObstructionFunctorCoefficient α)
  τ₂ := whiskerLeft (Σ ⋙ ShortComplex.π₁) (NatTrans.rightDerived α 1)
  τ₃ := rightDerivedOneIndexedImageCoefficient α Σ
  comm₁₂ := by
    apply NatTrans.ext
    intro j
    exact nativeInjectiveCokernelComparison_coefficient α (Σ.obj j) (hΣ j)
  comm₂₃ := by
    apply NatTrans.ext
    intro j
    exact (rightDerivedOneObstructionImageCoefficient_projection α (Σ.obj j)).symm

variable (F)

/-- **Original family transformations map the actual natural short exact sequences.**
Let \(\eta:\Sigma\to\Sigma'\) be a natural transformation between indexed
families of original short exact sequences. The original obstruction,
degree-one first-object and residual-image functors send \(\eta\) to an
actual map of the natural obstruction short complexes.

Source: derived here. -/
def rightDerivedOneObstructionDiagramSourceMap
    (Σ Σ' : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) (hΣ' : ∀ j : J, (Σ'.obj j).ShortExact)
    (η : Σ ⟶ Σ') :
    F.rightDerivedOneObstructionDiagram Σ hΣ ⟶ F.rightDerivedOneObstructionDiagram Σ' hΣ' where
  τ₁ := whiskerRight η F.rightDerivedOneObstructionFunctor
  τ₂ := whiskerRight η F.rightDerivedOneFirstObjectFunctor
  τ₃ := whiskerRight η F.rightDerivedOneResidualImageFunctor
  comm₁₂ := by
    apply NatTrans.ext
    intro j
    change F.rightDerivedOneObstructionFunctor.map (η.app j) ≫
        F.rightDerivedOneObstructionInclusion (Σ'.obj j) (hΣ' j) =
      F.rightDerivedOneObstructionInclusion (Σ.obj j) (hΣ j) ≫
        (F.rightDerived 1).map (η.app j).τ₁
    rw [rightDerivedOneObstructionFunctor_map]
    exact F.nativeInjectiveCokernelComparison_naturality _ _ (η.app j)
  comm₂₃ := by
    apply NatTrans.ext
    intro j
    exact F.rightDerivedOneResidualImageProjection.naturality (η.app j)

end CategoryTheory.Functor
