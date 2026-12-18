/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientMorphisms
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationNativeEndpointEquations

/-!
# Actual endpoint identification of the coefficient complex comparisons

The upper term comparison has the original mapped inclusion as characteristic
composite with the native upper inclusion. The reverse lower term comparison has
the original mapped projection as characteristic composite with the native lower
projection. Native monicity/epicity then identifies these term maps with the
endpoint components of the already-constructed actual complex morphisms.

Source: the original native endpoint equations, native cycles/kernel and
opcycles/cokernel charts, and the native characteristic comparison-map equations.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual upper term comparison has the mapped native inclusion as composite.**
For the stated abelian categories, actual integer cochain `K`, additive `F`, and
cut `n`,
\[
  (\eta^+_{\mathrm{term}})_n(\iota_{FK,n})_n=F((\iota_{K,n})_n).
\]
The comparison uses the original outgoing-kernel map, without preservation assumed.

Source: actual native upper endpoint equations and `kernelComparison_comp_ι`. -/
lemma upperSmartTermCoefficientMap_comp_ι (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    upperSmartTermCoefficientMap K F n ≫
        (((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n).f n =
      F.map ((K.ιTruncLE n).f n) := by
  let T := (F.mapHomologicalComplex (.up ℤ)).obj K
  let eK := K.truncLEXIsoCycles n
  let eT := T.truncLEXIsoCycles n
  let kK := (K.sc n).cyclesIsoKernel
  let kT := (T.sc n).cyclesIsoKernel
  have hk : kK.hom ≫ kernel.ι (K.sc n).g = K.iCycles n := by
    simp only [kK, ShortComplex.cyclesIsoKernel_hom, kernel.lift_ι]
  have ht : kT.inv ≫ T.iCycles n = kernel.ι (T.sc n).g := by
    simp only [kT, ShortComplex.cyclesIsoKernel_inv, ShortComplex.liftCycles_i]
  rw [ιTruncLE_endpoint_eq_cyclesChart_iCycles, ιTruncLE_endpoint_eq_cyclesChart_iCycles]
  change upperSmartTermCoefficientMap K F n ≫ (eT.hom ≫ T.iCycles n) =
    F.map (eK.hom ≫ K.iCycles n)
  calc
    _ = F.map eK.hom ≫ F.map kK.hom ≫ kernelComparison (K.sc n).g F ≫
        (kT.inv ≫ T.iCycles n) := by
      simp only [upperSmartTermCoefficientMap, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
    _ = F.map eK.hom ≫ F.map kK.hom ≫
        (kernelComparison (K.sc n).g F ≫ kernel.ι (F.map (K.sc n).g)) := by rw [ht]
    _ = F.map (eK.hom ≫ (kK.hom ≫ kernel.ι (K.sc n).g)) := by
      rw [kernelComparison_comp_ι, F.map_comp, F.map_comp]
    _ = _ := by rw [hk]

/-- **The native upper complex component is the actual outgoing-kernel comparison.**
For the same actual `K,F,n` and categories,
\[
  (\eta^+_{F,K})_n=(\eta^+_{\mathrm{term}})_n.
\]
This identifies the actual constructed chain morphism component without an expected term map.

Source: mapped-inclusion characteristic equations and native component monicity. -/
lemma upperSmartCoefficientMorphism_f_endpoint (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (upperSmartCoefficientMorphism K F n).f n = upperSmartTermCoefficientMap K F n := by
  apply (cancel_mono ((((F.mapHomologicalComplex (.up ℤ)).obj K).ιTruncLE n).f n)).1
  have h := congrArg (fun φ ↦ φ.f n) (upperSmartCoefficientMorphism_comp_ι K F n)
  exact h.trans (upperSmartTermCoefficientMap_comp_ι K F n).symm

/-- **Actual lower term comparison has the mapped native projection as composite.**
For the same stated abelian categories, actual integer cochain `K`, additive `F`,
and cut `n`,
\[
  (\pi_{FK,n})_n(\eta^-_{\mathrm{term}})_n=F((\pi_{K,n})_n).
\]
The map direction is the native cokernel-comparison direction.

Source: actual projection endpoint equations and `π_comp_cokernelComparison`. -/
lemma π_comp_lowerSmartTermCoefficientMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n).f n ≫
        lowerSmartTermCoefficientMap K F n = F.map ((K.πTruncGE n).f n) := by
  let T := (F.mapHomologicalComplex (.up ℤ)).obj K
  let eK := K.truncGEXIsoOpcycles n
  let eT := T.truncGEXIsoOpcycles n
  let qK := (K.sc n).opcyclesIsoCokernel
  let qT := (T.sc n).opcyclesIsoCokernel
  have hk : cokernel.π (K.sc n).f ≫ qK.inv = K.pOpcycles n := by
    simp only [qK, ShortComplex.opcyclesIsoCokernel_inv, cokernel.π_desc]
  have ht : T.pOpcycles n ≫ qT.hom = cokernel.π (T.sc n).f := by
    simp only [qT, ShortComplex.opcyclesIsoCokernel_hom, ShortComplex.p_descOpcycles]
  have hp : (K.πTruncGE n).f n = K.pOpcycles n ≫ eK.inv := by
    calc
      _ = ((K.πTruncGE n).f n ≫ eK.hom) ≫ eK.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := congrArg (fun x ↦ x ≫ eK.inv) (πTruncGE_endpoint_comp_opcyclesChart K n)
  calc
    _ = T.pOpcycles n ≫ qT.hom ≫ cokernelComparison (K.sc n).f F ≫
        F.map qK.inv ≫ F.map eK.inv := by
      unfold lowerSmartTermCoefficientMap
      rw [← Category.assoc, πTruncGE_endpoint_comp_opcyclesChart]
    _ = (cokernel.π (F.map (K.sc n).f) ≫ cokernelComparison (K.sc n).f F) ≫
        F.map qK.inv ≫ F.map eK.inv := by rw [← Category.assoc, ht]
    _ = F.map (cokernel.π (K.sc n).f ≫ qK.inv) ≫ F.map eK.inv := by
      rw [π_comp_cokernelComparison, F.map_comp, Category.assoc]
    _ = F.map (K.pOpcycles n ≫ eK.inv) := by rw [hk, F.map_comp]
    _ = _ := congrArg F.map hp.symm

/-- **The native lower complex component is the actual incoming-cokernel comparison.**
For the same actual `K,F,n` and categories,
\[
  (\eta^-_{F,K})_n=(\eta^-_{\mathrm{term}})_n.
\]

Source: actual mapped-projection equations and native component epicity. -/
lemma lowerSmartCoefficientMorphism_f_endpoint (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (lowerSmartCoefficientMorphism K F n).f n = lowerSmartTermCoefficientMap K F n := by
  apply (cancel_epi ((((F.mapHomologicalComplex (.up ℤ)).obj K).πTruncGE n).f n)).1
  have h := congrArg (fun φ ↦ φ.f n) (π_comp_lowerSmartCoefficientMorphism K F n)
  exact h.trans (π_comp_lowerSmartTermCoefficientMap K F n).symm

end CochainComplex
