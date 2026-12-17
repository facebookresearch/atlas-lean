/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ComplexHomologyFunctorComparison

/-!
# Original cycles of ordinary unbounded complexes under exact functors

The native short-complex cycle comparison is exposed at every degree of an
arbitrary homological complex. Its original inclusion and map naturality are
retained, so the chart supplies representative-level information.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Original unbounded cycle comparison.**

For additive homology-preserving \(F:C\to D\) between abelian categories and
every ordinary \(c\)-complex \(K\), native cycles satisfy
\(Z_i(F_cK)\simeq F(Z_iK)\).

Source: derived here.
-/
def exactFunctorCyclesIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

/-- **Original cycle inclusion under the exact comparison.**

Writing \(\zeta_i\) for the native cycle chart,
\(F(\iota_i)\circ\zeta_i=\iota_i^{F_cK}\).

Source: derived here.
-/
@[reassoc]
theorem exactFunctorCyclesIso_hom_iCycles (K : HomologicalComplex C c) (i : I) :
    (exactFunctorCyclesIso F K i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- **Inverse original cycle inclusion chart.**

The same native chart satisfies
\(\iota_i^{F_cK}\circ\zeta_i^{-1}=F(\iota_i)\).

Source: derived here.
-/
@[reassoc]
theorem exactFunctorCyclesIso_inv_iCycles (K : HomologicalComplex C c) (i : I) :
    (exactFunctorCyclesIso F K i).inv ≫
        ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) := by
  rw [← exactFunctorCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]

/-- **Original unbounded cycle-map naturality.**

For an actual \(f:K\to L\), the native chart satisfies
\(\zeta_i(L)\circ Z_i(F_cf)=F(Z_if)\circ\zeta_i(K)\).

Source: derived here.
-/
@[reassoc]
theorem exactFunctorCyclesIso_hom_naturality
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    cyclesMap ((F.mapHomologicalComplex c).map f) i ≫
        (exactFunctorCyclesIso F L i).hom =
      (exactFunctorCyclesIso F K i).hom ≫ F.map (cyclesMap f i) :=
  ShortComplex.mapCyclesIso_hom_naturality F ((shortComplexFunctor C c i).map f)

/-- **Inverse original unbounded cycle-map naturality.**

For the same actual \(f\),
\(\zeta_i(L)^{-1}\circ F(Z_if)=Z_i(F_cf)\circ\zeta_i(K)^{-1}\).

Source: derived here.
-/
@[reassoc]
theorem exactFunctorCyclesIso_inv_naturality
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    F.map (cyclesMap f i) ≫ (exactFunctorCyclesIso F L i).inv =
      (exactFunctorCyclesIso F K i).inv ≫
        cyclesMap ((F.mapHomologicalComplex c).map f) i :=
  ShortComplex.mapCyclesIso_inv_naturality F ((shortComplexFunctor C c i).map f)

/-- **An original cycle map is determined by its mapped cycle inclusion.**

For \(x:A\to Z_iK\), the actual original cycle representative is retained:
\(F(\iota_i\circ x)=F(\iota_i)\circ F(x)\).

Source: derived here.
-/
theorem exactFunctorCyclesIso_original_representative
    (K : HomologicalComplex C c) (i : I) {A : C} (x : A ⟶ K.cycles i) :
    F.map x ≫ (exactFunctorCyclesIso F K i).inv ≫
        ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (x ≫ K.iCycles i) := by
  rw [exactFunctorCyclesIso_inv_iCycles_assoc, Functor.map_comp]

/-- **Original cycle inclusion for a composite complex map.**

For \(f:K\to L\), \(g:L\to M\), mapped cycle representatives retain
\(F(Z_i(g)\circ Z_i(f))\).

Source: derived here.
-/
theorem exactFunctorCyclesIso_comp_naturality
    {K L M : HomologicalComplex C c} (f : K ⟶ L) (g : L ⟶ M) (i : I) :
    cyclesMap ((F.mapHomologicalComplex c).map f) i ≫
      cyclesMap ((F.mapHomologicalComplex c).map g) i ≫
      (exactFunctorCyclesIso F M i).hom =
    (exactFunctorCyclesIso F K i).hom ≫ F.map (cyclesMap f i ≫ cyclesMap g i) := by
  rw [exactFunctorCyclesIso_hom_naturality, ← Category.assoc,
    exactFunctorCyclesIso_hom_naturality, Category.assoc, Functor.map_comp]

end HomologicalComplex
