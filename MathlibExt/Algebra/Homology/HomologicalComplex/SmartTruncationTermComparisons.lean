/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Canonical coefficient comparisons at smart truncation terms

The endpoint term of a smart upper truncation is the actual cycles object; its
coefficient comparison uses the native kernel comparison. The endpoint term of a
smart lower truncation is the actual opcycles object; the canonical reverse
coefficient comparison uses the native cokernel comparison. Kernel preservation
makes the first map an isomorphism; cokernel preservation makes the second one an
isomorphism. These term comparisons are distinct from homology preservation at
the truncation endpoint, which uses the opposite one-sided hypothesis.

Source: native truncation endpoint term isomorphisms, cycles/kernel and
opcycles/cokernel isomorphisms, and native kernel/cokernel comparison maps.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Canonical upper smart endpoint term comparison.**
For abelian `C : Type uC`, `Category.{vC} C`, abelian `D : Type uD`,
`Category.{vD} D`, actual integer cochain `K`, additive `F : C ⥤ D`, and `n : ℤ`,
the actual map is
\[
  F((\tau_{\le n}K)^n)\longrightarrow(\tau_{\le n}FK)^n.
\]
It uses the native kernel comparison for the actual outgoing map `(K.sc n).g`;
no kernel-preservation conclusion is supplied as an input.

Source: native `truncLEXIsoCycles`, `cyclesIsoKernel`, and `kernelComparison`. -/
noncomputable def upperSmartTermCoefficientMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    F.obj ((K.truncLE n).X n) ⟶
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncLE n).X n :=
  (F.mapIso (K.truncLEXIsoCycles n)).hom ≫
    (F.mapIso (K.sc n).cyclesIsoKernel).hom ≫ kernelComparison (K.sc n).g F ≫
    ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).cyclesIsoKernel).inv ≫
    (((F.mapHomologicalComplex (.up ℤ)).obj K).truncLEXIsoCycles n).inv

/-- **Canonical reverse lower smart endpoint term comparison.**
For the same abelian categories, actual integer cochain `K`, additive coefficient
`F`, and `n : ℤ`, the canonical reverse map is
\[
  (\tau_{\ge n}FK)^n\longrightarrow F((\tau_{\ge n}K)^n).
\]
It uses the native cokernel comparison of the actual incoming map `(K.sc n).f`.
Its direction is kept explicit; no exactness of `F` is assumed.

Source: native `truncGEXIsoOpcycles`, `opcyclesIsoCokernel`, and `cokernelComparison`. -/
noncomputable def lowerSmartTermCoefficientMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE n).X n ⟶
      F.obj ((K.truncGE n).X n) :=
  (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGEXIsoOpcycles n).hom ≫
    ((((F.mapHomologicalComplex (.up ℤ)).obj K).sc n).opcyclesIsoCokernel).hom ≫
    cokernelComparison (K.sc n).f F ≫
    (F.mapIso (K.sc n).opcyclesIsoCokernel).inv ≫
    (F.mapIso (K.truncGEXIsoOpcycles n)).inv

/-- **Preservation of the actual outgoing kernel makes the upper term map invertible.**
For the same abelian categories, actual integer cochain `K`, additive `F`, and
degree `n`, assume preservation only of the native kernel diagram of `(K.sc n).g`.
Then
\[
  F((\tau_{\le n}K)^n)\xrightarrow{\sim}(\tau_{\le n}FK)^n.
\]
Cokernel preservation and global homology preservation are not required.

Source: native isomorphy of the actual kernel comparison and native endpoint charts. -/
lemma isIso_upperSmartTermCoefficientMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesLimit (parallelPair (K.sc n).g 0) F] :
    IsIso (upperSmartTermCoefficientMap K F n) := by
  unfold upperSmartTermCoefficientMap
  infer_instance

/-- **Preservation of the actual incoming cokernel makes the lower term map invertible.**
For the same abelian categories, actual integer cochain `K`, additive `F`, and
degree `n`, assume preservation only of the native cokernel diagram of `(K.sc n).f`.
Then
\[
  (\tau_{\ge n}FK)^n\xrightarrow{\sim}F((\tau_{\ge n}K)^n).
\]
Kernel preservation or flatness is not an input.

Source: native isomorphy of the cokernel comparison and actual endpoint term charts. -/
lemma isIso_lowerSmartTermCoefficientMap (K : CochainComplex C ℤ)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesColimit (parallelPair (K.sc n).f 0) F] :
    IsIso (lowerSmartTermCoefficientMap K F n) := by
  unfold lowerSmartTermCoefficientMap
  infer_instance

end CochainComplex
