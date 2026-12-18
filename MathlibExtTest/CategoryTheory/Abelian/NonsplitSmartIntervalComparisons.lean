/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalOneSidedComparisons
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalSupportedIteration
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitCorrectSideTruncationComparisons

/-!
# Genuine nonexact coefficients on nonzero native intervals

The original integral four-map quotient `X` and coefficient `T=(ZMod4)^2` are
retained. The representable `Hom(X,-)` fails the original cokernel projection's
epicity test, and tensor with `T` fails the original four-map's monicity test.
Nevertheless the correct single exactness side compares their actual interval
complexes. The source single complexes use different actual windows `[0,1]` and
`[-1,0]`. Their mapped intervals remain nonzero: the first retains `id_X`, and
the second retains the nonzero first coordinate of `T`.

Source: the reviewed original nonsplit coefficient client and the new one-sided
interval comparisons; all actual interval consequences are proved here.
-/

@[expose] public section

namespace CategoryTheory.NonsplitSmartIntervalComparisons

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open CochainComplex HomologicalComplex
open NonsplitIntegralHomTensorBoundary NonsplitCorrectSideTruncationComparisons

/-- **The actual torsion single complex in degree zero.**
In `ModuleCat.{0} ℤ`, take the original `X=coker(4)` and the native integer
single complex, with actual term support in the window `[0,1]`:
\[
 K_X=X[0].
\]

Source: native `singleFunctor` on the unchanged original nonsplit quotient object. -/
noncomputable def torsionSingle : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (singleFunctor (ModuleCat.{0} ℤ) 0).obj X

instance : torsionSingle.IsStrictlyGE 0 := by
  dsimp [torsionSingle]
  infer_instance

instance : torsionSingle.IsStrictlyLE 1 := by
  letI : torsionSingle.IsStrictlyLE 0 := by dsimp [torsionSingle]; infer_instance
  exact torsionSingle.isStrictlyLE_of_le 0 1 (by lia)

/-- **The actual integral single complex in degree zero.**
In `ModuleCat.{0} ℤ`, use the original unit module `U=ℤ` and the native single
complex, supported in the distinct literal window `[-1,0]`:
\[
 K_U=\mathbb Z[0].
\]

Source: native `singleFunctor` on the unchanged integral source of the four-map. -/
noncomputable def integralSingle : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (singleFunctor (ModuleCat.{0} ℤ) 0).obj U

instance : integralSingle.IsStrictlyLE 0 := by
  dsimp [integralSingle]
  infer_instance

instance : integralSingle.IsStrictlyGE (-1) := by
  letI : integralSingle.IsStrictlyGE 0 := by dsimp [integralSingle]; infer_instance
  exact integralSingle.isStrictlyGE_of_ge (-1) 0 (by lia)

/-- **The nonsplit representable retains the actual two-cut comparison.**
For the original `X=coker(4)` in `ModuleCat ℤ`, let `H=Hom(X,-)` and
`K_X=X[0]`. Native representability gives kernel preservation and strict lower
support gives the remaining zero-map cokernel condition. Thus
\[
 H(\tau_{\le1}\tau_{\ge0}K_X)\simeq
 \tau_{\le1}\tau_{\ge0}(HK_X).
\]

Source: the new lower-supported interval comparison and native representable limit preservation. -/
noncomputable def nonsplitHomIntervalIso :
    (homCoefficient.mapHomologicalComplex (.up ℤ)).obj
        ((torsionSingle.truncGE 0).truncLE 1) ≅
      (((homCoefficient.mapHomologicalComplex (.up ℤ)).obj torsionSingle).truncGE 0).truncLE 1 :=
  smartIntervalIsoOfStrictlyGE torsionSingle homCoefficient 0 1

/-- **The nonflat tensor retains the actual two-cut comparison.**
For `T=(ZMod4)^2` over `ℤ`, put `F=(-)⊗T` and `K_U=ℤ[0]`. Native tensor
preserves cokernels, while strict upper support earns the remaining zero kernel:
\[
 F(\tau_{\le0}\tau_{\ge-1}K_U)\simeq
 \tau_{\le0}\tau_{\ge-1}(FK_U).
\]

Source: the new upper-supported interval comparison and native tensor colimit preservation. -/
noncomputable def nonflatTensorIntervalIso :
    (tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj
        ((integralSingle.truncGE (-1)).truncLE 0) ≅
      (((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj
        integralSingle).truncGE (-1)).truncLE 0 :=
  smartIntervalIsoOfStrictlyLE integralSingle tensorCoefficient (-1) 0

/-- **The original nonsplit Hom failure is retained beside the interval Iso.**
For the actual integral quotient `q:ℤ→X` and `H=Hom(X,-)`, the interval
comparison above does not require that the original coefficient image be epic:
\[
 \neg\operatorname{Epi}(Hq).
\]

Source: the unchanged reviewed original cokernel/client obstruction. -/
lemma nonsplitHom_original_q_not_epi : ¬ Epi (homCoefficient.map q) :=
  homCoefficient_map_q_not_epi

/-- **The original nonflat tensor failure is retained beside the interval Iso.**
For the original four-map `i:ℤ→ℤ` and `F=(-)⊗(ZMod4)^2`, the native interval
comparison does not require the original coefficient image to stay monic:
\[
 \neg\operatorname{Mono}(Fi).
\]

Source: the unchanged reviewed original tensor/four-map obstruction. -/
lemma nonflatTensor_original_four_not_mono :
    ¬ Mono (tensorCoefficient.map fourEmbedding) :=
  tensorCoefficient_map_four_not_mono

/-- **The mapped torsion single complex retains the original nonzero identity.**
For `X=coker(4)` over `ℤ`, `H=Hom(X,-)` and `K_X=X[0]`, its degree-zero term
is the actual group `Hom(X,X)`. The original nonzero identity yields
\[
 HK_X\not\simeq0.
\]

Source: derived here by native evaluation, the single-term chart and the original `id_X≠0`. -/
lemma nonsplitHom_mappedSingle_not_isZero :
    ¬ IsZero ((homCoefficient.mapHomologicalComplex (.up ℤ)).obj torsionSingle) := by
  intro hz
  have h0 := (HomologicalComplex.eval AddCommGrpCat (.up ℤ) 0).map_isZero hz
  let e : ((homCoefficient.mapHomologicalComplex (.up ℤ)).obj torsionSingle).X 0 ≅
      homCoefficient.obj X :=
    homCoefficient.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) X)
  have hX : IsZero (homCoefficient.obj X) := IsZero.of_iso h0 e.symm
  have h := congrArg (fun f : homCoefficient.obj X ⟶ homCoefficient.obj X =>
    f.hom (𝟙 X)) ((IsZero.iff_id_eq_zero _).1 hX)
  change (𝟙 X : X ⟶ X) = 0 at h
  exact originalCokernel_id_ne_zero h

/-- **The original tensor coefficient is a nonzero module.**
For the actual `T=(ZMod4)^2` as an integral module, the element `(1,0)` gives
\[
 T\not\simeq0.
\]

Source: derived here by evaluating the native identity at the first actual coordinate. -/
lemma actualTensorCoefficient_not_isZero : ¬ IsZero T := by
  intro hz
  have h := congrArg (fun f : T ⟶ T => f.hom ((1, 0) : T))
    ((IsZero.iff_id_eq_zero T).1 hz)
  have h1 := congrArg Prod.fst h
  change (1 : ZMod 4) = 0 at h1
  exact one_ne_zero h1

/-- **The mapped integral single complex retains the nonzero tensor coefficient.**
For `F=(-)⊗T`, `T=(ZMod4)^2` and `K_U=ℤ[0]`, the degree-zero chart is
`F(ℤ)≅T` by the native tensor unit. Consequently
\[
 FK_U\not\simeq0.
\]

Source: derived here by native evaluation, the single-term chart and the tensor unit Iso. -/
lemma nonflatTensor_mappedSingle_not_isZero :
    ¬ IsZero ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj integralSingle) := by
  intro hz
  have h0 := (HomologicalComplex.eval (ModuleCat.{0} ℤ) (.up ℤ) 0).map_isZero hz
  let e : ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj integralSingle).X 0 ≅ T :=
    tensorCoefficient.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) U) ≪≫ λ_ T
  exact actualTensorCoefficient_not_isZero (IsZero.of_iso h0 e.symm)

/-- **The actual source Hom interval is nonzero.**
For the original nonsplit `X`, `H=Hom(X,-)` and `K_X=X[0]`, the supported
interval chart identifies the coefficient source with the nonzero mapped single:
\[
 H(\tau_{\le1}\tau_{\ge0}K_X)\not\simeq0.
\]

Source: derived here from the actual supported interval Iso and the retained identity. -/
lemma nonsplitHom_sourceInterval_not_isZero :
    ¬ IsZero ((homCoefficient.mapHomologicalComplex (.up ℤ)).obj
      ((torsionSingle.truncGE 0).truncLE 1)) := by
  intro hz
  let e := (homCoefficient.mapHomologicalComplex (.up ℤ)).mapIso
    (smartIntervalSupportedIso torsionSingle 0 1)
  exact nonsplitHom_mappedSingle_not_isZero (IsZero.of_iso hz e.symm)

/-- **The actual source tensor interval is nonzero.**
For `T=(ZMod4)^2`, `F=(-)⊗T` and `K_U=ℤ[0]`, the supported interval chart
retains the original nonzero tensor coefficient:
\[
 F(\tau_{\le0}\tau_{\ge-1}K_U)\not\simeq0.
\]

Source: derived here from the supported interval Iso and the nonzero tensor single. -/
lemma nonflatTensor_sourceInterval_not_isZero :
    ¬ IsZero ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj
      ((integralSingle.truncGE (-1)).truncLE 0)) := by
  intro hz
  let e := (tensorCoefficient.mapHomologicalComplex (.up ℤ)).mapIso
    (smartIntervalSupportedIso integralSingle (-1) 0)
  exact nonflatTensor_mappedSingle_not_isZero (IsZero.of_iso hz e.symm)

/-- **The actual target Hom interval remains nonzero.**
For original `X`, `H=Hom(X,-)` and `K_X=X[0]`, the correct one-sided native
comparison transports the nonzero original source interval into
\[
 \tau_{\le1}\tau_{\ge0}(HK_X)\not\simeq0.
\]

Source: derived here from the actual nonsplit Hom interval Iso and its nonzero source. -/
lemma nonsplitHom_targetInterval_not_isZero :
    ¬ IsZero ((((homCoefficient.mapHomologicalComplex (.up ℤ)).obj
      torsionSingle).truncGE 0).truncLE 1) := by
  intro hz
  exact nonsplitHom_sourceInterval_not_isZero (IsZero.of_iso hz nonsplitHomIntervalIso)

/-- **The actual target tensor interval remains nonzero.**
For actual `T=(ZMod4)^2`, `F=(-)⊗T` and `K_U=ℤ[0]`, the correct one-sided
native comparison transports its original nonzero interval into
\[
 \tau_{\le0}\tau_{\ge-1}(FK_U)\not\simeq0.
\]

Source: derived here from the actual nonflat tensor interval Iso and its nonzero source. -/
lemma nonflatTensor_targetInterval_not_isZero :
    ¬ IsZero ((((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj
      integralSingle).truncGE (-1)).truncLE 0) := by
  intro hz
  exact nonflatTensor_sourceInterval_not_isZero (IsZero.of_iso hz nonflatTensorIntervalIso)

end CategoryTheory.NonsplitSmartIntervalComparisons
