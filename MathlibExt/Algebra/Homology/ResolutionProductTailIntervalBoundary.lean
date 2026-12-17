/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteConnecting

/-!
# Original interval quotient boundaries in the chosen product tails

The three original interval-cokernel isomorphisms compare the native
quotient sequence with the physical short exact sequence of three tail
quotients. homology-boundary naturality preserves the connecting
map and hence its cycle kernel, with the original first-layer projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

private def cutArrow (a b : ℤ) (hab : a ≤ b) :
    ((-b : ℤ) : EInt) ⟶ ((-a : ℤ) : EInt) :=
  homOfLE (by simp; omega)

private abbrev cutTriangle (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :=
  mk₂ (cutArrow b c hbc) (cutArrow a b hab)

/-- The physical quotient sequence keeps the original direct upper tail map. -/
def physicalTriangleSequence (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    ShortComplex (CochainComplex D ℤ) :=
  CategoryTheory.Abelian.cokernelTriangleSequence
    (K.dualResolutionTailMap b c hbc) (K.dualResolutionTailMap a b hab)
    (K.dualResolutionTailMap a c (hab.trans hbc))
    (K.dualResolutionTailMap_comp a b c hab hbc)

theorem physicalTriangleSequence_shortExact (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (physicalTriangleSequence K a b c hab hbc).ShortExact :=
  CategoryTheory.Abelian.cokernelTriangleSequence_shortExact _ _ _ _

private abbrev nativeTriangleSequence (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :=
  intervalQuotientSequence K.dualResolutionTailEIntFunctor (cutTriangle a b c hab hbc)

/-- The interval sequence is compared through the three earned
original interval-cokernel isomorphisms. -/
def intervalPhysicalSequenceIso (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    intervalQuotientSequence K.dualResolutionTailEIntFunctor
        (mk₂ (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp; omega))
          (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp; omega))) ≅
      physicalTriangleSequence K a b c hab hbc := by
  refine ShortComplex.isoMk
    (K.dualResolutionTailIntervalComplexIso b c hbc)
    (K.dualResolutionTailIntervalComplexIso a c (hab.trans hbc))
    (K.dualResolutionTailIntervalComplexIso a b hab) ?_ ?_
  · apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
      (cutArrow b c hbc)))).1
    dsimp [physicalTriangleSequence, intervalQuotientSequence,
      CategoryTheory.Abelian.cokernelTriangleSequence,
      dualResolutionTailIntervalComplexIso]
    simpa only [Category.assoc, cokernel.mapIso_hom, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, Category.id_comp, Category.comp_id] using
      congrArg (fun t => t ≫ cokernel.π (K.dualResolutionTailMap a c (hab.trans hbc)))
        (K.dualResolutionTailNegCutIso_map a b hab).symm
  · apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
      (cutArrow a c (hab.trans hbc))))).1
    dsimp [physicalTriangleSequence, intervalQuotientSequence,
      CategoryTheory.Abelian.cokernelTriangleSequence,
      dualResolutionTailIntervalComplexIso]
    simp only [Category.assoc, cokernel.mapIso_hom, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, Category.id_comp, Category.comp_id]

/-- The physical connecting map is the boundary of the original
three quotient complexes. -/
def physicalTriangleConnecting (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (cokernel (K.dualResolutionTailMap a b hab)).homology n ⟶
      (cokernel (K.dualResolutionTailMap b c hbc)).homology (n + 1) :=
  (physicalTriangleSequence_shortExact K a b c hab hbc).δ n (n + 1)
    (by change n + 1 = n + 1; rfl)

/-- The original spectral-object connecting map retains both physical
interval-homology comparisons and their signs. -/
@[reassoc]
theorem intervalConnecting_physical (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    K.dualResolutionTailSpectralObject.δ
        (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp; omega))
        n (n + 1) (by omega) ≫
      (K.dualResolutionTailIntervalHomologyIso b c (n + 1) hbc).hom =
        (K.dualResolutionTailIntervalHomologyIso a b n hab).hom ≫
          physicalTriangleConnecting K a b c n hab hbc := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (intervalPhysicalSequenceIso K a b c hab hbc).hom
    (intervalQuotientSequence_shortExact K.dualResolutionTailEIntFunctor
      (fun f => K.dualResolutionTailEIntFunctor_map_mono f) (cutTriangle a b c hab hbc))
    (physicalTriangleSequence_shortExact K a b c hab hbc) n (n + 1)
    (by change n + 1 = n + 1; rfl)

/-- The same interval comparison preserves the boundary for any
two explicitly adjacent total degrees. -/
@[reassoc]
theorem intervalBoundary_physical (a b c n₀ n₁ : ℤ) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : n₀ + 1 = n₁) :
    K.dualResolutionTailSpectralObject.δ
        (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp; omega)) n₀ n₁ hn ≫
      (K.dualResolutionTailIntervalHomologyIso b c n₁ hbc).hom =
        (K.dualResolutionTailIntervalHomologyIso a b n₀ hab).hom ≫
          (physicalTriangleSequence_shortExact K a b c hab hbc).δ n₀ n₁ hn := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (intervalPhysicalSequenceIso K a b c hab hbc).hom
    (intervalQuotientSequence_shortExact K.dualResolutionTailEIntFunctor
      (fun f => K.dualResolutionTailEIntFunctor_map_mono f) (cutTriangle a b c hab hbc))
    (physicalTriangleSequence_shortExact K a b c hab hbc) n₀ n₁ hn

/-- The finite interval cycle object computes the physical
connecting kernel; the comparison is constructed by kernel.mapIso. -/
def intervalCyclesPhysicalIso (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    K.dualResolutionTailSpectralObject.cycles
        (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp; omega))
        (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp; omega)) n ≅
      kernel (physicalTriangleConnecting K a b c n hab hbc) :=
  kernel.mapIso _ _ (K.dualResolutionTailIntervalHomologyIso a b n hab)
    (K.dualResolutionTailIntervalHomologyIso b c (n + 1) hbc)
    (by exact intervalConnecting_physical K a b c n hab hbc)

@[reassoc]
theorem intervalCyclesPhysicalIso_ι (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (intervalCyclesPhysicalIso K a b c n hab hbc).hom ≫
      kernel.ι (physicalTriangleConnecting K a b c n hab hbc) =
        K.dualResolutionTailSpectralObject.iCycles
          (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp; omega))
          (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp; omega)) n ≫
        (K.dualResolutionTailIntervalHomologyIso a b n hab).hom :=
  kernel.lift_ι _ _ _

/-- Replacing the displayed composite by the original direct tail map
changes only the middle cokernel through its equality isomorphism. -/
def compositePhysicalSequenceIso (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    cokernelCompShortComplex (K.dualResolutionTailMap b c hbc)
        (K.dualResolutionTailMap a b hab) ≅
      physicalTriangleSequence K a b c hab hbc := by
  refine ShortComplex.isoMk (Iso.refl _)
    (cokernelIsoOfEq (K.dualResolutionTailMap_comp a b c hab hbc)) (Iso.refl _) ?_ ?_
  · apply (cancel_epi (cokernel.π (K.dualResolutionTailMap b c hbc))).1
    dsimp [physicalTriangleSequence, CategoryTheory.Abelian.cokernelTriangleSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id,
      cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
      π_comp_cokernelIsoOfEq_hom]
  · apply (cancel_epi (cokernel.π
      (K.dualResolutionTailMap b c hbc ≫ K.dualResolutionTailMap a b hab))).1
    dsimp [physicalTriangleSequence, CategoryTheory.Abelian.cokernelTriangleSequence,
      cokernelCompShortComplex, kernelCokernelCompSequence]
    simp only [Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id,
      cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
      π_comp_cokernelIsoOfEq_hom]

/-- The original physical boundary is unchanged by the middle composite
cokernel comparison. -/
theorem physicalConnecting_eq_composite (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    physicalTriangleConnecting K a b c n hab hbc =
      (cokernelCompShortComplex_shortExact
        (K.dualResolutionTailMap b c hbc) (K.dualResolutionTailMap a b hab)).δ
        n (n + 1) (by change n + 1 = n + 1; rfl) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (compositePhysicalSequenceIso K a b c hab hbc).hom
    (cokernelCompShortComplex_shortExact
      (K.dualResolutionTailMap b c hbc) (K.dualResolutionTailMap a b hab))
    (physicalTriangleSequence_shortExact K a b c hab hbc) n (n + 1)
    (by change n + 1 = n + 1; rfl)
  simpa only [compositePhysicalSequenceIso, ShortComplex.isoMk,
    Iso.refl_hom, homologyMap_id,
    Category.id_comp, Category.comp_id] using h.symm

/-- The physical finite boundary is the original full first-layer
connecting map followed by its finite next-tail projection. -/
@[reassoc]
theorem physicalConnecting_finiteProjection (p n : ℤ) (r : ℕ) :
    physicalTriangleConnecting K p (p + 1) ((p + 1) + 1 + (r : ℤ)) n
        (by omega) (by omega) =
      connecting K p n ≫ homologyMap (cokernel.π
        (K.dualResolutionTailMap (p + 1) ((p + 1) + 1 + (r : ℤ)) (by omega))) (n + 1) := by
  rw [physicalConnecting_eq_composite]
  exact (connecting_projection K p r n).symm

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
