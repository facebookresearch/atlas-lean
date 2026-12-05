/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionTailShiftedHomotopy
public import MathlibExt.Algebra.Homology.HomologicalComplexCokernelHomotopy
public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteWindow

/-!
# Homotopies on the actual shifted finite product windows

The original resolution homotopy gives adjacent tail comparisons. Their
compatibility at both cuts descends through the actual physical cokernels,
from the source window [p+1,b+1) to the target window [p,b).

The operator is the actual descended native total homotopy. Its epsilon
and total-flip sigma factors are inherited, and its homotopy equation
retains both differential terms.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

noncomputable section

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
  {f g : K ⟶ L}
  [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]

/-- A degree-zero bicomplex comparison induces the actual comparison of
the same chosen product tails. No same-cut homotopy equivalence is asserted. -/
def dualResolutionTailHom (f : K ⟶ L) (p : ℤ) :
    L.dualResolutionTail p ⟶ K.dualResolutionTail p := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail p
  exact (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (resolutionTailHom f p) (ComplexShape.down ℤ)).op

/-- Degree-zero comparison maps retain the original physical cut maps. -/
@[reassoc]
theorem dualResolutionTailHom_cut_naturality
    (f : K ⟶ L) (p b : ℤ) (hpb : p ≤ b) :
    L.dualResolutionTailMap p b hpb ≫ dualResolutionTailHom f p =
      dualResolutionTailHom f b ≫ K.dualResolutionTailMap p b hpb := by
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail b
  letI := L.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail b
  have h := congrArg (fun φ => total.map φ (ComplexShape.down ℤ))
    (resolutionTailHom_cut_naturality f p b hpb)
  simp only [total.map_comp] at h
  have hu := congrArg
    (fun φ => (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map φ.op) h
  simpa only [dualResolutionTailHom, dualResolutionTailMap,
    op_comp, Functor.map_comp] using hu.symm

/-- The identity comparison is the identity on the actual selected tail. -/
theorem dualResolutionTailHom_id
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    dualResolutionTailHom (𝟙 K) p = 𝟙 (K.dualResolutionTail p) := by
  letI := K.hasTotal_resolutionTail p
  simp only [dualResolutionTailHom, resolutionTailHom, Functor.map_id,
    total.map_id, op_id]

/-- Product-tail comparisons compose in the native unop order. -/
theorem dualResolutionTailHom_comp
    {M : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    [M.HasTotal (ComplexShape.down ℤ)]
    (f : K ⟶ L) (f' : L ⟶ M) (p : ℤ) :
    dualResolutionTailHom (f ≫ f') p =
      dualResolutionTailHom f' p ≫ dualResolutionTailHom f p := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail p
  letI := M.hasTotal_resolutionTail p
  simp only [dualResolutionTailHom, resolutionTailHom, Functor.map_comp,
    total.map_comp, op_comp]

/-- The original shifted-tail comparison on the actual chosen product
totals, with the variance supplied by the native unop functor. -/
def dualResolutionTailShiftHom (f : K ⟶ L) (p : ℤ) :
    L.dualResolutionTail (p + 1) ⟶ K.dualResolutionTail p := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail (p + 1)
  exact (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (resolutionTailShiftHom f p) (ComplexShape.down ℤ)).op

/-- The shifted comparison is the original adjacent-tail inclusion
followed by the actual degree-zero comparison. -/
theorem dualResolutionTailShiftHom_factor (f : K ⟶ L) (p : ℤ) :
    dualResolutionTailShiftHom f p =
      L.dualResolutionTailMap p (p + 1) (by omega) ≫ dualResolutionTailHom f p := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail (p + 1)
  simp only [dualResolutionTailShiftHom, resolutionTailShiftHom,
    dualResolutionTailHom, dualResolutionTailMap,
    total.map_comp, op_comp, Functor.map_comp]

/-- The same shifted comparison also factors through the actual higher
tail comparison and target adjacent-tail inclusion. -/
theorem dualResolutionTailShiftHom_factor_higher (f : K ⟶ L) (p : ℤ) :
    dualResolutionTailShiftHom f p =
      dualResolutionTailHom f (p + 1) ≫ K.dualResolutionTailMap p (p + 1) (by omega) := by
  rw [dualResolutionTailShiftHom_factor,
    dualResolutionTailHom_cut_naturality f p (p + 1) (by omega)]

/-- The shifted identity comparison retains the actual adjacent-tail map. -/
theorem dualResolutionTailShiftHom_id
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    dualResolutionTailShiftHom (𝟙 K) p =
      K.dualResolutionTailMap p (p + 1) (by omega) := by
  rw [dualResolutionTailShiftHom_factor, dualResolutionTailHom_id, Category.comp_id]

/-- Both physical cut inclusions commute with the actual comparison. -/
theorem dualResolutionTailShiftHom_cut_naturality
    (f : K ⟶ L) (p b : ℤ) (hpb : p ≤ b) :
    L.dualResolutionTailMap (p + 1) (b + 1) (by omega) ≫
        dualResolutionTailShiftHom f p =
      dualResolutionTailShiftHom f b ≫ K.dualResolutionTailMap p b hpb := by
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail b
  letI := L.hasTotal_resolutionTail (p + 1)
  letI := L.hasTotal_resolutionTail (b + 1)
  have h := congrArg (fun φ => total.map φ (ComplexShape.down ℤ))
    (resolutionTailShiftHom_cut_naturality f p b hpb)
  simp only [total.map_comp] at h
  have hu := congrArg
    (fun φ => (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map φ.op) h
  simpa only [dualResolutionTailShiftHom, dualResolutionTailMap,
    op_comp, Functor.map_comp] using hu.symm

/-- Native signed totalization and native unop give the actual adjacent
product-tail homotopy, before passage to finite quotients. -/
def dualResolutionTailShiftHomotopy
    (h : Homotopy (flipMap f) (flipMap g)) (p : ℤ) :
    Homotopy (dualResolutionTailShiftHom f p) (dualResolutionTailShiftHom g p) := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail (p + 1)
  exact (resolutionTailShiftTotalHomotopy h p).unop

/-- The upper-cut homotopy and lower-cut homotopy have precisely the
compatibility required for descent through the physical cokernels. -/
theorem dualResolutionTailShiftHomotopy_cut_naturality
    (h : Homotopy (flipMap f) (flipMap g))
    (p b : ℤ) (hpb : p ≤ b) (i j : ℤ) :
    (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)).f i ≫
        (dualResolutionTailShiftHomotopy h p).hom i j =
      (dualResolutionTailShiftHomotopy h b).hom i j ≫
        (K.dualResolutionTailMap p b hpb).f j := by
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail b
  letI := L.hasTotal_resolutionTail (p + 1)
  letI := L.hasTotal_resolutionTail (b + 1)
  have hraw := resolutionTailShiftTotalHomotopy_cut_naturality h p b hpb j i
  have hu := congrArg Quiver.Hom.unop hraw
  simpa only [dualResolutionTailShiftHomotopy, Homotopy.unop_hom,
    dualResolutionTailMap, unop_comp] using hu.symm

/-- The actual comparison on the original shifted finite product windows. -/
def dualResolutionFiniteWindowHom (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    cokernel (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ⟶
      cokernel (K.dualResolutionTailMap p b hpb) :=
  cokernel.map
    (L.dualResolutionTailMap (p + 1) (b + 1) (by omega))
    (K.dualResolutionTailMap p b hpb)
    (dualResolutionTailShiftHom f b) (dualResolutionTailShiftHom f p)
    (dualResolutionTailShiftHom_cut_naturality f p b hpb)

/-- The actual degree-zero comparison of the original same-cut finite
quotients, induced from the comparison on both tails. -/
def dualResolutionFiniteWindowSameCutHom (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    cokernel (L.dualResolutionTailMap p b hpb) ⟶
      cokernel (K.dualResolutionTailMap p b hpb) :=
  cokernel.map (L.dualResolutionTailMap p b hpb) (K.dualResolutionTailMap p b hpb)
    (dualResolutionTailHom f b) (dualResolutionTailHom f p)
    (dualResolutionTailHom_cut_naturality f p b hpb)

/-- The actual projection from a larger physical finite window to the
smaller one, with its original numerator and upper-cut map. -/
def dualResolutionFiniteWindowProjection
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)]
    (p b c : ℤ) (hpb : p ≤ b) (hbc : b ≤ c) :
    cokernel (K.dualResolutionTailMap p c (hpb.trans hbc)) ⟶
      cokernel (K.dualResolutionTailMap p b hpb) :=
  cokernel.map (K.dualResolutionTailMap p c (hpb.trans hbc))
    (K.dualResolutionTailMap p b hpb) (K.dualResolutionTailMap b c hbc) (𝟙 _) (by
      rw [Category.comp_id]
      exact (K.dualResolutionTailMap_comp p b c hpb hbc).symm)

@[reassoc]
private theorem dualResolutionFiniteWindowProjection_π
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)]
    (p b c : ℤ) (hpb : p ≤ b) (hbc : b ≤ c) :
    cokernel.π (K.dualResolutionTailMap p c (hpb.trans hbc)) ≫
        dualResolutionFiniteWindowProjection K p b c hpb hbc =
      cokernel.π (K.dualResolutionTailMap p b hpb) := by
  simp only [dualResolutionFiniteWindowProjection, cokernel.map,
    cokernel.π_desc, Category.id_comp]

@[reassoc]
private theorem dualResolutionFiniteWindowHom_projection (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ≫
        dualResolutionFiniteWindowHom f p b hpb =
      dualResolutionTailShiftHom f p ≫
        cokernel.π (K.dualResolutionTailMap p b hpb) := by
  simp only [dualResolutionFiniteWindowHom, cokernel.map, cokernel.π_desc]

@[reassoc]
private theorem dualResolutionFiniteWindowSameCutHom_projection (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    cokernel.π (L.dualResolutionTailMap p b hpb) ≫
        dualResolutionFiniteWindowSameCutHom f p b hpb =
      dualResolutionTailHom f p ≫
        cokernel.π (K.dualResolutionTailMap p b hpb) := by
  simp only [dualResolutionFiniteWindowSameCutHom, cokernel.map, cokernel.π_desc]

/-- Actual finite quotient comparisons retain the native composition order. -/
theorem dualResolutionFiniteWindowSameCutHom_comp
    {M : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    [M.HasTotal (ComplexShape.down ℤ)]
    (f : K ⟶ L) (f' : L ⟶ M) (p b : ℤ) (hpb : p ≤ b) :
    dualResolutionFiniteWindowSameCutHom (f ≫ f') p b hpb =
      dualResolutionFiniteWindowSameCutHom f' p b hpb ≫
        dualResolutionFiniteWindowSameCutHom f p b hpb := by
  apply (cancel_epi (cokernel.π (M.dualResolutionTailMap p b hpb))).1
  rw [dualResolutionFiniteWindowSameCutHom_projection, dualResolutionTailHom_comp,
    Category.assoc, dualResolutionFiniteWindowSameCutHom_projection_assoc,
    dualResolutionFiniteWindowSameCutHom_projection]

/-- The shifted finite comparison factors through the actual bare shifted
window and degree-zero finite comparison. This identifies the relative
homotopy endpoints without a supplied quotient isomorphism. -/
theorem dualResolutionFiniteWindowHom_factor (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    dualResolutionFiniteWindowHom f p b hpb =
      dualResolutionFiniteWindowHom (𝟙 L) p b hpb ≫
        dualResolutionFiniteWindowSameCutHom f p b hpb := by
  apply (cancel_epi
    (cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)))).1
  calc
    cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ≫
        dualResolutionFiniteWindowHom f p b hpb =
      L.dualResolutionTailMap p (p + 1) (by omega) ≫ dualResolutionTailHom f p ≫
        cokernel.π (K.dualResolutionTailMap p b hpb) := by
      rw [dualResolutionFiniteWindowHom_projection, dualResolutionTailShiftHom_factor,
        Category.assoc]
    _ = cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ≫
        dualResolutionFiniteWindowHom (𝟙 L) p b hpb ≫
          dualResolutionFiniteWindowSameCutHom f p b hpb := by
      rw [dualResolutionFiniteWindowHom_projection_assoc,
        dualResolutionTailShiftHom_id,
        dualResolutionFiniteWindowSameCutHom_projection]

/-- The same physical relative comparison factors in the other order
through the higher finite comparison and target shifted window. -/
theorem dualResolutionFiniteWindowHom_factor_higher (f : K ⟶ L)
    (p b : ℤ) (hpb : p ≤ b) :
    dualResolutionFiniteWindowHom f p b hpb =
      dualResolutionFiniteWindowSameCutHom f (p + 1) (b + 1) (by omega) ≫
        dualResolutionFiniteWindowHom (𝟙 K) p b hpb := by
  apply (cancel_epi
    (cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)))).1
  calc
    cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ≫
        dualResolutionFiniteWindowHom f p b hpb =
      dualResolutionTailHom f (p + 1) ≫ K.dualResolutionTailMap p (p + 1) (by omega) ≫
        cokernel.π (K.dualResolutionTailMap p b hpb) := by
      rw [dualResolutionFiniteWindowHom_projection, dualResolutionTailShiftHom_factor_higher,
        Category.assoc]
    _ = cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ≫
        dualResolutionFiniteWindowSameCutHom f (p + 1) (b + 1) (by omega) ≫
          dualResolutionFiniteWindowHom (𝟙 K) p b hpb := by
      rw [dualResolutionFiniteWindowSameCutHom_projection_assoc,
        dualResolutionFiniteWindowHom_projection,
        dualResolutionTailShiftHom_id]

/-- The actual degree-zero finite comparisons commute with the original
upper-cut projections. These are the required finite tower maps. -/
@[reassoc]
theorem dualResolutionFiniteWindowSameCutHom_upper_naturality (f : K ⟶ L)
    (p b c : ℤ) (hpb : p ≤ b) (hbc : b ≤ c) :
    dualResolutionFiniteWindowProjection L p b c hpb hbc ≫
        dualResolutionFiniteWindowSameCutHom f p b hpb =
      dualResolutionFiniteWindowSameCutHom f p c (hpb.trans hbc) ≫
        dualResolutionFiniteWindowProjection K p b c hpb hbc := by
  apply (cancel_epi
    (cokernel.π (L.dualResolutionTailMap p c (hpb.trans hbc)))).1
  calc
    cokernel.π (L.dualResolutionTailMap p c (hpb.trans hbc)) ≫
        (dualResolutionFiniteWindowProjection L p b c hpb hbc ≫
          dualResolutionFiniteWindowSameCutHom f p b hpb) =
      dualResolutionTailHom f p ≫ cokernel.π (K.dualResolutionTailMap p b hpb) := by
      rw [← Category.assoc, dualResolutionFiniteWindowProjection_π,
        dualResolutionFiniteWindowSameCutHom_projection]
    _ = cokernel.π (L.dualResolutionTailMap p c (hpb.trans hbc)) ≫
        (dualResolutionFiniteWindowSameCutHom f p c (hpb.trans hbc) ≫
          dualResolutionFiniteWindowProjection K p b c hpb hbc) := by
      rw [dualResolutionFiniteWindowSameCutHom_projection_assoc,
        dualResolutionFiniteWindowProjection_π]

/-- The original cofinal projection followed by the actual first-layer
finite inclusion is precisely the bare shifted physical window. -/
theorem dualResolutionFiniteWindowFirstLayer_cofinal
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p b : ℤ) (hpb : p + 1 ≤ b) :
    dualResolutionFiniteWindowProjection K (p + 1) b (b + 1) hpb (by omega) ≫
        (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f =
      dualResolutionFiniteWindowHom (𝟙 K) p b (by omega) := by
  apply (cancel_epi
    (cokernel.π (K.dualResolutionTailMap (p + 1) (b + 1) (by omega)))).1
  rw [← Category.assoc, dualResolutionFiniteWindowProjection_π,
    dualResolutionFiniteWindowHom_projection, dualResolutionTailShiftHom_id]
  simp only [dualResolutionTailFirstLayerFiniteShortComplex,
    CategoryTheory.Abelian.cokernelTriangleSequence,
    cokernel.map, cokernel.π_desc, Category.id_comp]

@[reassoc]
private theorem firstLayerFinite_f_projection
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p b : ℤ) (hpb : p + 1 ≤ b) :
    cokernel.π (K.dualResolutionTailMap (p + 1) b hpb) ≫
        (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f =
      K.dualResolutionTailMap p (p + 1) (by omega) ≫
        cokernel.π (K.dualResolutionTailMap p b (by omega)) := by
  simp only [dualResolutionTailFirstLayerFiniteShortComplex,
    CategoryTheory.Abelian.cokernelTriangleSequence,
    cokernel.map, cokernel.π_desc, Category.id_comp]

@[reassoc]
private theorem firstLayerFinite_g_projection
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p b : ℤ) (hpb : p + 1 ≤ b) :
    cokernel.π (K.dualResolutionTailMap p b (by omega)) ≫
        (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).g =
      cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega)) := by
  simp only [dualResolutionTailFirstLayerFiniteShortComplex,
    CategoryTheory.Abelian.cokernelTriangleSequence,
    cokernel.map, cokernel.π_desc, Category.id_comp]

/-- The actual first-layer finite sequences compare through the original
degree-zero bicomplex map, with all three quotient maps retained. -/
def dualResolutionFirstLayerFiniteComparison (f : K ⟶ L)
    (p b : ℤ) (hpb : p + 1 ≤ b) :
    L.dualResolutionTailFirstLayerFiniteShortComplex p b hpb ⟶
      K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb where
  τ₁ := dualResolutionFiniteWindowSameCutHom f (p + 1) b hpb
  τ₂ := dualResolutionFiniteWindowSameCutHom f p b (by omega)
  τ₃ := dualResolutionFiniteWindowSameCutHom f p (p + 1) (by omega)
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (L.dualResolutionTailMap (p + 1) b hpb))).1
    calc
      cokernel.π (L.dualResolutionTailMap (p + 1) b hpb) ≫
          (dualResolutionFiniteWindowSameCutHom f (p + 1) b hpb ≫
            (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f) =
        dualResolutionTailHom f (p + 1) ≫ K.dualResolutionTailMap p (p + 1) (by omega) ≫
          cokernel.π (K.dualResolutionTailMap p b (by omega)) := by
        rw [← Category.assoc, dualResolutionFiniteWindowSameCutHom_projection,
          Category.assoc, firstLayerFinite_f_projection]
      _ = cokernel.π (L.dualResolutionTailMap (p + 1) b hpb) ≫
          ((L.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f ≫
            dualResolutionFiniteWindowSameCutHom f p b (by omega)) := by
        rw [firstLayerFinite_f_projection_assoc,
          dualResolutionFiniteWindowSameCutHom_projection,
          dualResolutionTailHom_cut_naturality_assoc]
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (L.dualResolutionTailMap p b (by omega)))).1
    rw [← Category.assoc, dualResolutionFiniteWindowSameCutHom_projection,
      Category.assoc, firstLayerFinite_g_projection,
      ← Category.assoc, firstLayerFinite_g_projection,
      dualResolutionFiniteWindowSameCutHom_projection]

/-- The actual first-layer finite comparison retains the native connecting
maps and the original higher-quotient comparison. -/
@[reassoc]
theorem dualResolutionFirstLayerFiniteComparison_delta_naturality
    (f : K ⟶ L) (p b n : ℤ) (hpb : p + 1 ≤ b) :
    (L.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          (dualResolutionFiniteWindowSameCutHom f (p + 1) b hpb) (n + 1) =
      HomologicalComplex.homologyMap
          (dualResolutionFiniteWindowSameCutHom f p (p + 1) (by omega)) n ≫
        (K.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb).δ
          n (n + 1) rfl := by
  simpa only [dualResolutionFirstLayerFiniteComparison] using
    HomologicalComplex.HomologySequence.δ_naturality
      (dualResolutionFirstLayerFiniteComparison f p b hpb)
      (L.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb)
      (K.dualResolutionTailFirstLayerFiniteShortComplex_shortExact p b hpb)
      n (n + 1) rfl

/-- The actual relative finite-window homotopy is earned by shifted cut
compatibility and evaluated cokernel descent. No finite quotient model or
same-cut homotopy equivalence is supplied. -/
def dualResolutionFiniteWindowHomotopy
    (h : Homotopy (flipMap f) (flipMap g))
    (p b : ℤ) (hpb : p ≤ b) :
    Homotopy (dualResolutionFiniteWindowHom f p b hpb)
      (dualResolutionFiniteWindowHom g p b hpb) :=
  HomologicalComplex.cokernelMapHomotopy
    (L.dualResolutionTailMap (p + 1) (b + 1) (by omega))
    (K.dualResolutionTailMap p b hpb)
    (dualResolutionTailShiftHom_cut_naturality f p b hpb)
    (dualResolutionTailShiftHom_cut_naturality g p b hpb)
    (dualResolutionTailShiftHomotopy h b) (dualResolutionTailShiftHomotopy h p)
    (fun i j => dualResolutionTailShiftHomotopy_cut_naturality h p b hpb i j)

/-- The original paired comparison homotopy earns the actual one-step
cofinal relative homotopy on the higher-to-lower finite first-layer maps.
Every endpoint is identified through the original cut projections. -/
def dualResolutionFiniteFirstLayerRelativeHomotopy
    (M : K ⟶ L) (N : L ⟶ K)
    (h : Homotopy (flipMap (M ≫ N)) (flipMap (𝟙 K)))
    (p b : ℤ) (hpb : p + 1 ≤ b) :
    Homotopy
      (dualResolutionFiniteWindowProjection K (p + 1) b (b + 1) hpb (by omega) ≫
        dualResolutionFiniteWindowSameCutHom N (p + 1) b hpb ≫
          dualResolutionFiniteWindowSameCutHom M (p + 1) b hpb ≫
            (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f)
      (dualResolutionFiniteWindowProjection K (p + 1) b (b + 1) hpb (by omega) ≫
        (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f) := by
  have hφ :
      dualResolutionFiniteWindowHom (M ≫ N) p b (by omega) =
        dualResolutionFiniteWindowProjection K (p + 1) b (b + 1) hpb (by omega) ≫
          dualResolutionFiniteWindowSameCutHom N (p + 1) b hpb ≫
            dualResolutionFiniteWindowSameCutHom M (p + 1) b hpb ≫
              (K.dualResolutionTailFirstLayerFiniteShortComplex p b hpb).f := by
    rw [dualResolutionFiniteWindowHom_factor_higher,
      dualResolutionFiniteWindowSameCutHom_comp,
      ← dualResolutionFiniteWindowFirstLayer_cofinal K p b hpb]
    simp only [Category.assoc]
    rw [← dualResolutionFiniteWindowSameCutHom_upper_naturality_assoc
      M (p + 1) b (b + 1) hpb (by omega),
      ← dualResolutionFiniteWindowSameCutHom_upper_naturality_assoc
        N (p + 1) b (b + 1) hpb (by omega)]
  have hid := (dualResolutionFiniteWindowFirstLayer_cofinal K p b hpb).symm
  exact (Homotopy.ofEq hφ.symm).trans
    ((dualResolutionFiniteWindowHomotopy h p b (by omega)).trans (Homotopy.ofEq hid))

/-- The descended finite homotopy recovers the actual lower-cut product
homotopy under the two original physical quotient projections. -/
@[reassoc]
theorem dualResolutionFiniteWindowHomotopy_projection
    (h : Homotopy (flipMap f) (flipMap g))
    (p b : ℤ) (hpb : p ≤ b) (i j : ℤ) :
    (cokernel.π (L.dualResolutionTailMap (p + 1) (b + 1) (by omega))).f i ≫
        (dualResolutionFiniteWindowHomotopy h p b hpb).hom i j =
      (dualResolutionTailShiftHomotopy h p).hom i j ≫
        (cokernel.π (K.dualResolutionTailMap p b hpb)).f j :=
  HomologicalComplex.cokernelMapHomotopy_projection _ _ _ _ _ _ _ i j

/-- The actual finite-window comparison retains both cut maps in the
original tail cokernel sequences. -/
def dualResolutionFiniteWindowComparisonShortComplexMap
    (f : K ⟶ L) (p b : ℤ) (hpb : p ≤ b) :
    ShortComplex.cokernelSequence
        (L.dualResolutionTailMap (p + 1) (b + 1) (by omega)) ⟶
      ShortComplex.cokernelSequence (K.dualResolutionTailMap p b hpb) where
  τ₁ := dualResolutionTailShiftHom f b
  τ₂ := dualResolutionTailShiftHom f p
  τ₃ := dualResolutionFiniteWindowHom f p b hpb
  comm₁₂ := (dualResolutionTailShiftHom_cut_naturality f p b hpb).symm
  comm₂₃ := by
    simp only [dualResolutionFiniteWindowHom, cokernel.map, cokernel.π_desc]

private theorem tailCokernelSequence_shortExact
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p b : ℤ) (hpb : p ≤ b) :
    (ShortComplex.cokernelSequence (K.dualResolutionTailMap p b hpb)).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _
    mono_f := inferInstance
    epi_g := inferInstance }

/-- The actual shifted comparison commutes with the original connecting
maps and its upper-edge map by native homology-sequence naturality. -/
@[reassoc]
theorem dualResolutionFiniteWindowHom_connecting_naturality
    (f : K ⟶ L) (p b n : ℤ) (hpb : p ≤ b) :
    (tailCokernelSequence_shortExact L (p + 1) (b + 1) (by omega)).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (dualResolutionTailShiftHom f b) (n + 1) =
      HomologicalComplex.homologyMap (dualResolutionFiniteWindowHom f p b hpb) n ≫
        (tailCokernelSequence_shortExact K p b hpb).δ n (n + 1) rfl := by
  simpa only [dualResolutionFiniteWindowComparisonShortComplexMap] using
    HomologicalComplex.HomologySequence.δ_naturality
      (dualResolutionFiniteWindowComparisonShortComplexMap f p b hpb)
      (tailCokernelSequence_shortExact L (p + 1) (b + 1) (by omega))
      (tailCokernelSequence_shortExact K p b hpb) n (n + 1) rfl

end

end HomologicalComplex₂
