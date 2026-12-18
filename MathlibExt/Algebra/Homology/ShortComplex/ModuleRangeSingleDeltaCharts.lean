/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaSplittingDetection
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport
public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeComparisonSequences

/-!
# Intrinsic connecting maps of actual module kernel/range/cokernel sequences

For an arbitrary ring R and actual module arrow f, its native kernel/range
sequence and range/cokernel sequence are genuinely short exact. Their existing
preferred kernel and quotient endpoint isomorphisms give native connecting
maps in ker(f) and coker(f) coordinates, with the original positive shift.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]

/-- **The actual kernel/range sequence has its native connecting map in ker(f) coordinates.**
For Ring R and f:Arrow(ModuleCat R), let S=moduleKernelRangeSequenceFunctor.obj f.
Its genuine short exact proof and the actual firstIso:S.X₁≅ker(f) give
S.X₃[0]→ker(f)[1]. The source is the original range object, and no
expected split or projective model is assumed.

Source: derived here.
-/
def moduleKernelRangeSingleDelta (f : Arrow (ModuleCat.{v} R)) :
    (singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleKernelRangeSequenceFunctor.obj f).X₃ ⟶
      ((singleFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R f.hom.hom.ker))⟦(1 : ℤ)⟧ :=
  singleDeltaInCharts (moduleKernelRangeSequence_shortExact f)
    (moduleKernelRangeSequence_firstIso f)
    (Iso.refl (moduleKernelRangeSequenceFunctor.obj f).X₃)

/-- **The actual range/cokernel sequence has its native connecting map from coker(f).**
For Ring R and actual f, set S=moduleRangeCokernelSequenceFunctor.obj f.
The existing lastIso:S.X₃≅f.right/range(f) gives the native map from
that quotient single object to the original range single object shifted +1.
The lastIso inverse acts on the source; the underlying SES is unchanged.

Source: derived here.
-/
def moduleRangeCokernelSingleDelta (f : Arrow (ModuleCat.{v} R)) :
    (singleFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R (f.right ⧸ f.hom.hom.range)) ⟶
      ((singleFunctor (ModuleCat.{v} R) 0).obj
        (moduleRangeCokernelSequenceFunctor.obj f).X₁)⟦(1 : ℤ)⟧ :=
  singleDeltaInCharts (moduleRangeCokernelSequence_shortExact f)
    (Iso.refl (moduleRangeCokernelSequenceFunctor.obj f).X₁)
    (moduleRangeCokernelSequence_lastIso f)

/-- **The kernel chart formula postcomposes the native map by the shifted firstIso.**
For the same actual f over Ring R, moduleKernelRangeSingleDelta f is
δS;single(firstIso.hom)[1], where S is its original kernel/range SES.
This states the literal chosen endpoint variance and native sign.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_eq (f : Arrow (ModuleCat.{v} R)) :
    moduleKernelRangeSingleDelta f =
      (moduleKernelRangeSequence_shortExact f).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (moduleKernelRangeSequence_firstIso f).hom)⟦(1 : ℤ)⟧' :=
  singleDeltaInCharts_target_only _ _

/-- **The quotient chart formula precomposes by the unshifted lastIso inverse.**
For Ring R and the same actual f, moduleRangeCokernelSingleDelta f is
single(lastIso.inv);δS for its original range/cokernel SES S. The target
is the original range shifted +1, and no extra minus sign appears.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_eq (f : Arrow (ModuleCat.{v} R)) :
    moduleRangeCokernelSingleDelta f =
      (singleFunctor (ModuleCat.{v} R) 0).map
        (moduleRangeCokernelSequence_lastIso f).inv ≫
          (moduleRangeCokernelSequence_shortExact f).singleδ :=
  singleDeltaInCharts_source_only _ _

/-- **An actual module square gives the native kernel/range connecting-map square.**
For α:f→g over arbitrary Ring R, take its existing kernel/range sequence
morphism. The target kernel map is firstIso(f)⁻¹;α₁;firstIso(g), and
its source range map is α₃. These maps intertwine the actual charted δ.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    moduleKernelRangeSingleDelta f ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          ((moduleKernelRangeSequence_firstIso f).inv ≫
            (moduleKernelRangeSequenceFunctor.map α).τ₁ ≫
              (moduleKernelRangeSequence_firstIso g).hom))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (moduleKernelRangeSequenceFunctor.map α).τ₃ ≫
        moduleKernelRangeSingleDelta g := by
  simpa only [moduleKernelRangeSingleDelta, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using
      singleDeltaInCharts_naturality (moduleKernelRangeSequence_shortExact f)
        (moduleKernelRangeSequence_shortExact g) (moduleKernelRangeSequenceFunctor.map α)
        (moduleKernelRangeSequence_firstIso f) (Iso.refl _)
        (moduleKernelRangeSequence_firstIso g) (Iso.refl _)

/-- **An actual module square gives the native range/cokernel connecting-map square.**
For α:f→g, use its existing range/cokernel sequence morphism. The source
quotient map is lastIso(f)⁻¹;α₃;lastIso(g), and the shifted target
range map is α₁. They satisfy the native δ naturality equality on the
same original sequences and preferred quotient coordinates.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    moduleRangeCokernelSingleDelta f ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (moduleRangeCokernelSequenceFunctor.map α).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          ((moduleRangeCokernelSequence_lastIso f).inv ≫
            (moduleRangeCokernelSequenceFunctor.map α).τ₃ ≫
              (moduleRangeCokernelSequence_lastIso g).hom) ≫
        moduleRangeCokernelSingleDelta g := by
  simpa only [moduleRangeCokernelSingleDelta, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using
      singleDeltaInCharts_naturality (moduleRangeCokernelSequence_shortExact f)
        (moduleRangeCokernelSequence_shortExact g) (moduleRangeCokernelSequenceFunctor.map α)
        (Iso.refl _) (moduleRangeCokernelSequence_lastIso f)
        (Iso.refl _) (moduleRangeCokernelSequence_lastIso g)

/-- **The kernel/range connecting map detects splitting of its original SES.**
For Ring R and actual f, the map from range(f)[0] to ker(f)[1] vanishes
iff the actual moduleKernelRangeSequenceFunctor.obj f splits. The criterion
uses native δ and its invertible kernel chart, with no projectivity premise.

Source: derived here.
-/
theorem moduleKernelRangeSingleDelta_eq_zero_iff (f : Arrow (ModuleCat.{v} R)) :
    moduleKernelRangeSingleDelta f = 0 ↔
      Nonempty (moduleKernelRangeSequenceFunctor.obj f).Splitting :=
  singleDeltaInCharts_eq_zero_iff_splitting _ _ _

/-- **The range/cokernel connecting map detects splitting of its original SES.**
For Ring R and actual f, the quotient-coordinate connecting map vanishes
iff moduleRangeCokernelSequenceFunctor.obj f splits. Actual lastIso
cancellation identifies this with the same original native splitting obstruction.

Source: derived here.
-/
theorem moduleRangeCokernelSingleDelta_eq_zero_iff (f : Arrow (ModuleCat.{v} R)) :
    moduleRangeCokernelSingleDelta f = 0 ↔
      Nonempty (moduleRangeCokernelSequenceFunctor.obj f).Splitting :=
  singleDeltaInCharts_eq_zero_iff_splitting _ _ _

end CategoryTheory.ShortComplex
