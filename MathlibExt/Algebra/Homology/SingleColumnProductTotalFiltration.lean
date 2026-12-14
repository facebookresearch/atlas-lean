/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SingleColumnProductTotalTails

/-!
# The actual one-step image filtration on original total homology

The existing image filtration is the full original total homology at every
nonpositive cutoff and zero at every positive cutoff. Its actual graded
cokernel at zero reads the same total homology; every other graded
cokernel is zero. No filtration or graded-reader data is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hColumn : ∀ i r : ℤ, r ≠ 0 → IsZero ((M.X i).X r))

local notation "hneg" => fun i r hr => hColumn i r (ne_of_lt hr)
local notation "K" => M.dualResolutionTotal
local notation "F" n => productTotalHomologyFiltration M hneg n

/-- Every nonpositive actual filtration inclusion is an isomorphism to original total homology. -/
theorem singleColumnHomologyFiltration_ι_isIso (p n : ℤ) (hp : p ≤ 0) :
    IsIso ((F n).ι.app (p : OrderDual ℤ)) := by
  have hpN : p.toNat = 0 := by omega
  haveI : IsIso (kernel.ι (productTotalPrefixProjection M hneg p.toNat)) := by
    simpa only [hpN] using singleColumnTailZero_inclusion_isIso M hColumn
  let f := HomologicalComplex.homologyMap
    (kernel.ι (productTotalPrefixProjection M hneg p.toNat)) n
  haveI : IsIso f := by
    change IsIso ((HomologicalComplex.homologyFunctor C (.up ℤ) n).map
      (kernel.ι (productTotalPrefixProjection M hneg p.toNat)))
    infer_instance
  rw [productTotalHomologyFiltration_ι_app]
  change IsIso (image.ι f)
  haveI : Epi (image.ι f) := epi_image_of_epi f
  exact isIso_of_mono_of_epi (image.ι f)

/-- Every positive actual image-filtration object is zero. -/
theorem singleColumnHomologyFiltration_pos_isZero (p n : ℤ) (hp : 0 < p) :
    IsZero ((F n).obj (p : OrderDual ℤ)) := by
  let T := (productTotalNativeTailFunctor M hneg).obj (p : OrderDual ℤ)
  have hT : IsZero T := singleColumnTailPos_isZero M hColumn p hp
  have hH : IsZero (T.homology n) :=
    (HomologicalComplex.homologyFunctor C (.up ℤ) n).map_isZero hT
  let f := HomologicalComplex.homologyMap
    (kernel.ι (productTotalPrefixProjection M hneg p.toNat)) n
  have hf : f = 0 := hH.eq_of_src _ _
  have hι : image.ι f = 0 := by
    apply (cancel_epi (factorThruImage f)).1
    simp only [image.fac, hf, comp_zero]
  change IsZero (image f)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (image.ι f)).1
  simp only [Category.id_comp, zero_comp, hι]

/-- The zeroth filtration inclusion is the actual original-total homology reader. -/
def singleColumnHomologyFiltrationZeroIso (n : ℤ) :
    (F n).obj (0 : OrderDual ℤ) ≅ K.homology n := by
  haveI := singleColumnHomologyFiltration_ι_isIso M hColumn 0 n le_rfl
  exact asIso ((F n).ι.app (0 : OrderDual ℤ))

/-- Every actual filtration step except the step at zero is invertible. -/
theorem singleColumnHomologyStep_isIso (p n : ℤ) (hp : p ≠ 0) :
    IsIso (productTotalHomologyStep M hneg p n) := by
  by_cases hpneg : p < 0
  · haveI := singleColumnHomologyFiltration_ι_isIso M hColumn p n (by omega)
    haveI := singleColumnHomologyFiltration_ι_isIso M hColumn (p + 1) n (by omega)
    have heq : productTotalHomologyStep M hneg p n =
        (F n).ι.app (p + 1 : OrderDual ℤ) ≫ inv ((F n).ι.app (p : OrderDual ℤ)) := by
      apply (cancel_mono ((F n).ι.app (p : OrderDual ℤ))).1
      rw [productTotalHomologyStep_comp_ι, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
    rw [heq]
    infer_instance
  · have hS := singleColumnHomologyFiltration_pos_isZero M hColumn (p + 1) n (by omega)
    have hT := singleColumnHomologyFiltration_pos_isZero M hColumn p n (by omega)
    let e := hS.iso hT
    have heq : productTotalHomologyStep M hneg p n = e.hom := hS.eq_of_src _ _
    rw [heq]
    infer_instance

/-- The actual zeroth step vanishes because its positive source filtration piece is zero. -/
theorem singleColumnHomologyStep_zero (n : ℤ) :
    productTotalHomologyStep M hneg 0 n = 0 :=
  (singleColumnHomologyFiltration_pos_isZero M hColumn 1 n (by omega)).eq_of_src _ _

/-- The actual graded cokernel at zero is homology of the same original total. -/
def singleColumnHomologyGradedZeroIso (n : ℤ) :
    cokernel (productTotalHomologyStep M hneg 0 n) ≅ K.homology n :=
  eqToIso (congrArg (fun f => cokernel f) (singleColumnHomologyStep_zero M hColumn n)) ≪≫
    cokernelZeroIsoTarget ≪≫ singleColumnHomologyFiltrationZeroIso M hColumn n

/-- Every other actual graded cokernel is zero. -/
theorem singleColumnHomologyGraded_isZero (p n : ℤ) (hp : p ≠ 0) :
    IsZero (cokernel (productTotalHomologyStep M hneg p n)) := by
  haveI := singleColumnHomologyStep_isIso M hColumn p n hp
  have hπ : cokernel.π (productTotalHomologyStep M hneg p n) = 0 := by
    apply (cancel_epi (productTotalHomologyStep M hneg p n)).1
    simp only [cokernel.condition, comp_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (cokernel.π (productTotalHomologyStep M hneg p n))).1
  simp only [Category.comp_id, comp_zero, hπ]

end HomologicalComplex₂
