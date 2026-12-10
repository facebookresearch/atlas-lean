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

public import MathlibExt.Algebra.Homology.ResolutionProductTail

/-!
# Differential projections of the original chosen product total

The projection is the opposite of the native total-coproduct inclusion.
The native horizontal and vertical total differentials retain their actual
integer tensor-sign units. The original tail inclusion preserves every
coordinate, and its chain-map equation gives the tail differential formula.
No explicit product-total model or infinity comparison is supplied as a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂.CountableRoos

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

def actualTotalProjection (q r n : ℤ) (h : q + r = n) :
    K.dualResolutionTotal.X n ⟶ Opposite.unop ((K.X q).X r) :=
  (K.ιTotal (.down ℤ) q r n h).unop

/-- This is the native total differential followed by its actual original
coordinate projection, with both original summand maps retained. -/
@[reassoc]
theorem actualTotalDifferentialProjection (q r n : ℤ) (h : q + r = n + 1) :
    K.dualResolutionTotal.d n (n + 1) ≫ actualTotalProjection K q r (n + 1) h =
      (K.d₁ (.down ℤ) q r n).unop + (K.d₂ (.down ℤ) q r n).unop := by
  change ((K.total (.down ℤ)).d (n + 1) n).unop ≫
    (K.ιTotal (.down ℤ) q r (n + 1) h).unop = _
  rw [← unop_comp]
  change (K.ιTotal (.down ℤ) q r (n + 1) h ≫
    (K.D₁ (.down ℤ) (n + 1) n + K.D₂ (.down ℤ) (n + 1) n)).unop = _
  rw [comp_add, K.ι_D₁ (.down ℤ) (n + 1) n q r h,
    K.ι_D₂ (.down ℤ) (n + 1) n q r h, unop_add]

/-- The literal native tensor-sign formula, before any characteristic-two
simplification or concrete coordinate reindexing. -/
@[reassoc]
theorem actualTotalDifferentialProjection_signed (q r n : ℤ) (h : q + r = n + 1) :
    K.dualResolutionTotal.d n (n + 1) ≫ actualTotalProjection K q r (n + 1) h =
      (ComplexShape.ε₁ (.down ℤ) (.down ℤ) (.down ℤ) (q, r) •
        (((K.d q (q - 1)).f r) ≫
          K.ιTotal (.down ℤ) (q - 1) r n (by change q - 1 + r = n; omega))).unop +
      (ComplexShape.ε₂ (.down ℤ) (.down ℤ) (.down ℤ) (q, r) •
        ((K.X q).d r (r - 1) ≫
          K.ιTotal (.down ℤ) q (r - 1) n (by change q + (r - 1) = n; omega))).unop := by
  rw [actualTotalDifferentialProjection]
  rw [K.d₁_eq (.down ℤ)
    (show (.down ℤ).Rel q (q - 1) by change q - 1 + 1 = q; omega)
    r n (by change q - 1 + r = n; omega)]
  rw [K.d₂_eq (.down ℤ) q
    (show (.down ℤ).Rel r (r - 1) by change r - 1 + 1 = r; omega)
    n (by change q + (r - 1) = n; omega)]

/-- The actual original product-total projection restricts to the same
native coordinate of the original product tail. -/
@[reassoc]
theorem actualTotalProjection_tailInclusion (p q r n : ℤ) (h : q + r = n) :
    (K.dualResolutionTailInclusion p).f n ≫ actualTotalProjection K q r n h =
      K.dualResolutionTailDegreeProjection p q r n h := by
  letI := K.hasTotal_resolutionTail p
  change ((total.map (K.resolutionTailProjection p) (.down ℤ)).f n).unop ≫
    (K.ιTotal (.down ℤ) q r n h).unop =
      ((((K.resolutionTailProjection p).f q).f r) ≫
        (K.resolutionTail p).ιTotal (.down ℤ) q r n h).unop
  rw [← unop_comp, ιTotal_map]

/-- The tail formula follows from its actual inclusion chain map. It
retains both original native total-summand terms. -/
@[reassoc]
theorem actualTailDifferentialProjection (p q r n : ℤ) (h : q + r = n + 1) :
    (K.dualResolutionTail p).d n (n + 1) ≫
        K.dualResolutionTailDegreeProjection p q r (n + 1) h =
      (K.dualResolutionTailInclusion p).f n ≫
        ((K.d₁ (.down ℤ) q r n).unop + (K.d₂ (.down ℤ) q r n).unop) := by
  rw [← actualTotalProjection_tailInclusion]
  rw [← Category.assoc, ← (K.dualResolutionTailInclusion p).comm n (n + 1),
    Category.assoc, actualTotalDifferentialProjection]

end HomologicalComplex₂.CountableRoos
