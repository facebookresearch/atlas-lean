/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail

/-!
# Differential coordinates in the actual opposite product total

Dualizing the native total's two summand differential laws gives the two
incoming coordinate maps of the original product total. The resolution
coordinate carries the original `q.negOnePow` sign. No product model or
cohomology comparison is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HomologicalComplex₂

variable (K : HomologicalComplex₂ Ab.{u}ᵒᵖ (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)]

/-- The actual product-total projection is the opposite of its original
native coproduct inclusion. -/
def dualResolutionTotalDegreeProjection (q r n : ℤ) (h : q + r = n) :
    K.dualResolutionTotal.X n ⟶ Opposite.unop ((K.X q).X r) :=
  (K.ιTotal (.down ℤ) q r n h).unop

/-- The native total differential has exactly the two original incoming
coordinates, with the signed resolution-coordinate term retained. -/
theorem dualResolutionTotalDegreeProjection_d
    (q r n : ℤ) (h : q + r = n + 1) :
    K.dualResolutionTotal.d n (n + 1) ≫
        K.dualResolutionTotalDegreeProjection q r (n + 1) h =
      K.dualResolutionTotalDegreeProjection (q - 1) r n (by omega) ≫
          ((K.d q (q - 1)).f r).unop +
        q.negOnePow •
          (K.dualResolutionTotalDegreeProjection q (r - 1) n (by omega) ≫
            ((K.X q).d r (r - 1)).unop) := by
  have hq : (ComplexShape.down ℤ).Rel q (q - 1) := by
    change q - 1 + 1 = q
    omega
  have hr : (ComplexShape.down ℤ).Rel r (r - 1) := by
    change r - 1 + 1 = r
    omega
  have hd : K.ιTotal (.down ℤ) q r (n + 1) h ≫
      (K.total (.down ℤ)).d (n + 1) n =
      (K.d q (q - 1)).f r ≫
          K.ιTotal (.down ℤ) (q - 1) r n (by omega) +
        q.negOnePow •
          ((K.X q).d r (r - 1) ≫ K.ιTotal (.down ℤ) q (r - 1) n (by omega)) := by
    change K.ιTotal (.down ℤ) q r (n + 1) h ≫
        (K.D₁ (.down ℤ) (n + 1) n + K.D₂ (.down ℤ) (n + 1) n) = _
    rw [comp_add, ι_D₁, ι_D₂,
      K.d₁_eq (.down ℤ) hq r n (by omega),
      K.d₂_eq (.down ℤ) q hr n (by omega)]
    change (1 : ℤˣ) •
        ((K.d q (q - 1)).f r ≫ K.ιTotal (.down ℤ) (q - 1) r n (by omega)) +
      (ComplexShape.down ℤ).ε q •
        ((K.X q).d r (r - 1) ≫ K.ιTotal (.down ℤ) q (r - 1) n (by omega)) = _
    rw [one_smul, ComplexShape.ε_down_ℤ]
  have hu := congrArg Quiver.Hom.unop hd
  simpa only [dualResolutionTotalDegreeProjection, dualResolutionTotal,
    unop_comp, unop_add, unop_zsmul] using hu

/-- The product projection commutes with the original tail inclusion.
This is the opposite of the native coproduct-map inclusion law. -/
@[reassoc]
theorem dualResolutionTailInclusion_degreeProjection
    (a q r n : ℤ) (h : q + r = n) :
    (K.dualResolutionTailInclusion a).f n ≫
        K.dualResolutionTotalDegreeProjection q r n h =
      K.dualResolutionTailDegreeProjection a q r n h := by
  letI := K.hasTotal_resolutionTail a
  have hm : K.ιTotal (.down ℤ) q r n h ≫
      (total.map (K.resolutionTailProjection a) (.down ℤ)).f n =
      ((K.resolutionTailProjection a).f q).f r ≫
        (K.resolutionTail a).ιTotal (.down ℤ) q r n h := by
    rw [ιTotal_map]
  change ((total.map (K.resolutionTailProjection a) (.down ℤ)).f n).unop ≫
      (K.ιTotal (.down ℤ) q r n h).unop =
    (((K.resolutionTailProjection a).f q).f r ≫
      (K.resolutionTail a).ιTotal (.down ℤ) q r n h).unop
  rw [← unop_comp]
  exact congrArg Quiver.Hom.unop hm

/-- The differential of the same chosen product tail has the two original
incoming coordinate maps. Coordinates below the cutoff retain their zero
projection rather than a false first-layer comparison. -/
theorem dualResolutionTailDegreeProjection_d
    (a q r n : ℤ) (h : q + r = n + 1) :
    (K.dualResolutionTail a).d n (n + 1) ≫
        K.dualResolutionTailDegreeProjection a q r (n + 1) h =
      K.dualResolutionTailDegreeProjection a (q - 1) r n (by omega) ≫
          ((K.d q (q - 1)).f r).unop +
        q.negOnePow •
          (K.dualResolutionTailDegreeProjection a q (r - 1) n (by omega) ≫
            ((K.X q).d r (r - 1)).unop) := by
  let i := K.dualResolutionTailInclusion a
  rw [← K.dualResolutionTailInclusion_degreeProjection a q r (n + 1) h,
    ← Category.assoc, ← i.comm n (n + 1), Category.assoc,
    K.dualResolutionTotalDegreeProjection_d q r n h,
    comp_add, Linear.comp_units_smul, ← Category.assoc,
    K.dualResolutionTailInclusion_degreeProjection a (q - 1) r n (by omega),
    ← Category.assoc,
    K.dualResolutionTailInclusion_degreeProjection a q (r - 1) n (by omega)]

end HomologicalComplex₂
