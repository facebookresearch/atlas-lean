/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingCoefficients
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Native Hom coefficients of actual degreewise split diagrams

Let `S` be a short complex of homological complexes with an actual native
splitting in every degree. Opposite complexes reverse the shape and the short
complex, and native preadditive Yoneda then forms the Hom coefficient diagram.
The existing degreewise split coefficient API earns its short exactness under
this additive Hom functor. Its boundary coefficient square is the actual native
snake boundary square.

This construction can consume actual resolution diagrams. It does not assert
that an original nonsplit short exact sequence of objects has a degreewise
splitting, or identify a native Ext boundary with a resolution boundary without
the corresponding resolution comparison.

Source: native `HomologicalComplex.opFunctor`, native `ShortComplex.Splitting.op`,
native preadditive Yoneda, and the reviewed degreewise split connecting APIs.
-/

@[expose] public section

universe vC uC uI

namespace HomologicalComplex

open CategoryTheory Opposite

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {I : Type uI} {c : ComplexShape I}
variable (S : ShortComplex (HomologicalComplex C c))

/-- **Actual reversed short-complex diagram.**
For abelian `C : Type uC`, `Category.{vC} C`, `I : Type uI`, shape `c`, and an
actual short complex `S` of complexes in `C`, the diagram is
\[
  S^{\mathrm{op}}=(S_3^{\mathrm{op}}\to S_2^{\mathrm{op}}\to
    S_1^{\mathrm{op}})
\]
in `HomologicalComplex Cᵒᵖ c.symm`. The native opposite functor retains every index.

Source: native `ShortComplex.op` mapped by native `HomologicalComplex.opFunctor`. -/
def oppositeDegreewiseSplitDiagram :
    ShortComplex (HomologicalComplex Cᵒᵖ c.symm) :=
  S.op.map (HomologicalComplex.opFunctor C c)

/-- **Reversal of the actual degreewise splitting.**
For the same abelian `C`, morphism universe `vC`, index type `I`, shape `c`,
actual short complex `S`, given native degreewise splittings `t_i`, and `i : I`,
\[
  (S^{\mathrm{op}})_i\text{ has splitting }t_i^{\mathrm{op}}.
\]
The splitting is on the actual reversed evaluation short complex.

Source: native `ShortComplex.Splitting.op`, with the native opposite evaluation. -/
def oppositeDegreewiseSplitting
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting) (i : I) :
    ((S.oppositeDegreewiseSplitDiagram).map
      (HomologicalComplex.eval Cᵒᵖ c.symm i)).Splitting := by
  change ((S.map (HomologicalComplex.eval C c i)).op).Splitting
  exact (t i).op

/-- **Actual Hom coefficient diagram.**
For abelian `C : Type uC`, `Category.{vC} C`, index type `I`, shape `c`, an
actual short complex `S` of complexes in `C`, and coefficient `T : C`, the terms
are
\[
  \operatorname{Hom}(S_3,T)\to\operatorname{Hom}(S_2,T)
    \to\operatorname{Hom}(S_1,T)
\]
as complexes of `AddCommGrpCat.{vC}` with the actual reversed shape `c.symm`.

Source: native preadditive Yoneda applied to the actual opposite complex diagram. -/
def degreewiseHomCoefficientDiagram (T : C) :
    ShortComplex (HomologicalComplex AddCommGrpCat.{vC} c.symm) :=
  S.oppositeDegreewiseSplitDiagram.map
    ((preadditiveYoneda.obj T).mapHomologicalComplex c.symm)

/-- **Actual evaluation of the Hom diagram.**
In the same abelian `C`, morphism universe `vC`, index type `I`, shape `c`,
original short complex `S`, coefficient `T : C`, and degree `i : I`,
\[
  \operatorname{Hom}(S,T)_i=
    \operatorname{Hom}((S_i)^{\mathrm{op}},T).
\]
This is equality of the native evaluated short complexes and original degree maps.

Source: the defining native opposite and mapped-complex evaluations. -/
lemma degreewiseHomCoefficientDiagram_eval (T : C) (i : I) :
    (S.degreewiseHomCoefficientDiagram T).map
        (HomologicalComplex.eval AddCommGrpCat.{vC} c.symm i) =
      (S.map (HomologicalComplex.eval C c i)).op.map (preadditiveYoneda.obj T) := rfl

/-- **Earned degreewise splitting after Hom coefficients.**
For the same abelian `C`, index shape `c`, actual short complex `S`, its given
native degreewise splittings `t_i`, coefficient `T : C`, and `i : I`,
\[
  \operatorname{Hom}(S,T)_i\text{ is split by the image of }t_i^{\mathrm{op}}.
\]
No projectivity of the Hom coefficient or exactness assumption on this additive functor
is supplied.

Source: the reviewed `mappedDegreewiseSequenceSplitting` applied to native Yoneda. -/
def degreewiseHomCoefficientSplitting
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting) (T : C) (i : I) :
    ((S.degreewiseHomCoefficientDiagram T).map
      (HomologicalComplex.eval AddCommGrpCat.{vC} c.symm i)).Splitting :=
  mappedDegreewiseSequenceSplitting (S.oppositeDegreewiseSplitting t)
    (preadditiveYoneda.obj T) i

/-- **Earned short exactness of the actual Hom complexes.**
For abelian `C : Type uC`, `Category.{vC} C`, index type `I`, shape `c`, actual
short complex `S`, its given native degreewise splittings `t_i`, and `T : C`,
\[
  0\to\operatorname{Hom}(S_3,T)\to\operatorname{Hom}(S_2,T)
    \to\operatorname{Hom}(S_1,T)\to0
\]
is short exact in complexes with the actual shape `c.symm`.

Source: the reviewed `mappedDegreewiseSplitShortExact`, not an assumed Hom-exactness result. -/
theorem degreewiseHomCoefficientDiagram_shortExact
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting) (T : C) :
    (S.degreewiseHomCoefficientDiagram T).ShortExact :=
  mappedDegreewiseSplitShortExact (S.oppositeDegreewiseSplitting t)
    (preadditiveYoneda.obj T)

/-- **Native snake boundary compatibility for Hom coefficients.**
For abelian `C : Type uC`, `Category.{vC} C`, `I : Type uI`, shape `c`, actual
short complex `S`, given native degreewise splittings `t_i`, `b : T ⟶ T'`, and
`hij : c.symm.Rel i j`, the actual native boundary square is
\[
  \delta_T\,H_j\operatorname{Hom}(S_3,b)
    =H_i\operatorname{Hom}(S_1,b)\,\delta_{T'}.
\]
The Hom cochain morphisms come from native mapped preadditive Yoneda, with the
actual reversed shape and native connecting orientation.

Source: direct reuse of the reviewed
`degreewiseSplitMappedConnecting_coefficient_naturality`. -/
theorem degreewiseHomCoefficientDiagram_delta_naturality
    (t : ∀ i, (S.map (HomologicalComplex.eval C c i)).Splitting)
    {T T' : C} (b : T ⟶ T') (i j : I) (hij : c.symm.Rel i j) :
    (S.degreewiseHomCoefficientDiagram_shortExact t T).δ i j hij ≫
        homologyMap ((NatTrans.mapHomologicalComplex (preadditiveYoneda.map b)
          c.symm).app S.X₃.op) j =
      homologyMap ((NatTrans.mapHomologicalComplex (preadditiveYoneda.map b)
        c.symm).app S.X₁.op) i ≫
        (S.degreewiseHomCoefficientDiagram_shortExact t T').δ i j hij :=
  degreewiseSplitMappedConnecting_coefficient_naturality
    (S.oppositeDegreewiseSplitting t) (preadditiveYoneda.obj T)
    (preadditiveYoneda.obj T') (preadditiveYoneda.map b) i j hij

end HomologicalComplex
