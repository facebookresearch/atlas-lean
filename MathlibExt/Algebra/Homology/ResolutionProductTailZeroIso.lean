/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail

/-!
# The resolution-zero tail is the original chosen total

When the negative resolution cells are zero, projection onto the
nonnegative cells is an inverse to the original resolution-zero tail
inclusion in each degree. The original total's coproduct universal
property detects this equality after unop. No category-wide products
or new total comparison is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

private def totalProjection (i j n : ℤ) (h : i + j = n) :
    K.dualResolutionTotal.X n ⟶ Opposite.unop ((K.X i).X j) :=
  (K.ιTotal (.down ℤ) i j n h).unop

private theorem totalProjection_hom_ext (n : ℤ) {A : D}
    {f g : A ⟶ K.dualResolutionTotal.X n}
    (hfg : ∀ i j : ℤ, ∀ h : i + j = n,
      f ≫ totalProjection K i j n h = g ≫ totalProjection K i j n h) : f = g := by
  have hop : f.op = g.op := by
    apply total.hom_ext (.down ℤ)
    intro i j h
    simpa only [totalProjection, op_comp, Quiver.Hom.op_unop] using
      congrArg Quiver.Hom.op (hfg i j h)
  exact congrArg Quiver.Hom.unop hop

private theorem inclusion_totalProjection (i j n : ℤ) (h : i + j = n) :
    (K.dualResolutionTailInclusion 0).f n ≫ totalProjection K i j n h =
      K.dualResolutionTailDegreeProjection 0 i j n h := by
  letI := K.hasTotal_resolutionTail 0
  change ((total.map (K.resolutionTailProjection 0) (.down ℤ)).f n).unop ≫
      (K.ιTotal (.down ℤ) i j n h).unop =
    ((((K.resolutionTailProjection 0).f i).f j) ≫
      (K.resolutionTail 0).ιTotal (.down ℤ) i j n h).unop
  rw [← unop_comp, ιTotal_map]

private def zeroTailSection (n : ℤ) : K.dualResolutionTotal.X n ⟶
    (K.dualResolutionTail 0).X n :=
  (K.dualResolutionTailDegreeFanIsLimit 0 n).lift
    (Fan.mk (K.dualResolutionTotal.X n)
      (fun m => totalProjection K (n - (0 + (m : ℤ))) (0 + (m : ℤ)) n (by omega)))

private theorem zeroTailSection_projection (n : ℤ) (m : ℕ) :
    zeroTailSection K n ≫
      K.dualResolutionTailDegreeProjection 0 (n - (0 + (m : ℤ))) (0 + (m : ℤ)) n
        (by omega) =
      totalProjection K (n - (0 + (m : ℤ))) (0 + (m : ℤ)) n (by omega) :=
  (K.dualResolutionTailDegreeFanIsLimit 0 n).fac _ (Discrete.mk m)

include hz
private theorem zeroTailSection_inclusion (n : ℤ) :
    zeroTailSection K n ≫ (K.dualResolutionTailInclusion 0).f n =
      𝟙 (K.dualResolutionTotal.X n) := by
  apply totalProjection_hom_ext K n
  intro i j h
  rw [Category.assoc, inclusion_totalProjection, Category.id_comp]
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.le.dest hj
    obtain rfl : i = n - (0 + (m : ℤ)) := by omega
    exact zeroTailSection_projection K n m
  · have h0 := (hz i j (by omega)).unop
    rw [h0.eq_of_tgt (K.dualResolutionTailDegreeProjection 0 i j n h) 0,
      h0.eq_of_tgt (totalProjection K i j n h) 0, comp_zero]

/-- The original resolution-zero inclusion is an isomorphism, earned from
the negative-cell vanishing and total projection equations. -/
theorem isIso_dualResolutionTailInclusion_zero : IsIso (K.dualResolutionTailInclusion 0) := by
  letI : Epi (K.dualResolutionTailInclusion 0) :=
    HomologicalComplex.epi_of_epi_f _ (fun n => epi_of_epi_fac
      (zeroTailSection_inclusion K hz n))
  exact isIso_of_mono_of_epi _

end HomologicalComplex₂
