/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CoincidentSmartIntervalHomologyModel
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitSmartIntervalComparisons

/-!
# All-cut interchange and a genuine nonflat coincident-cut coefficient obstruction

Keep the original integral four-map `ℤ→ℤ` and original tensor coefficient
`T=(ZMod4)^2`. An integer cochain complex with this differential only from degree
zero to one has zero degree-zero homology. Its native coincident-cut interval is
therefore actually zero. After the original nonflat tensor functor, that
differential is zero and degree-zero homology is the nonzero coefficient `T`.
The mapped coincident interval is nonzero, whereas the coefficient image of the
original interval is zero. Both individual native cut orders still commute by
the earned all-cut theorem. This distinguishes all-cut interchange from a false
coefficient comparison without the actual local kernel preservation hypothesis.

Source: the original integral four-map/tensor data and the new native all-cut and
coincident homology models; all cochain and interval consequences are derived here.
-/

@[expose] public section

namespace CategoryTheory.NonflatCoincidentSmartCutObstruction

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex
open NonsplitIntegralHomTensorBoundary NonsplitCorrectSideTruncationComparisons
open NonsplitSmartIntervalComparisons

/-- **The actual integral four-map is the sole nonzero successor differential.**
In `ModuleCat.{0} ℤ`, retain the original `U=ℤ` and original monic
`fourEmbedding(x)=4x`. The actual integer complex has
\[
 K^i=\mathbb Z,\qquad d^{0,1}=4,\qquad d^{i,i+1}=0\ (i\ne0).
\]
Every pair of consecutive differentials has actual zero composite.

Source: derived here by native `CochainComplex.of` on the original integral map. -/
noncomputable def integralFourComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun (_ : ℤ) => U)
    (fun i => if i = 0 then fourEmbedding else 0) (by
      intro i
      by_cases hi : i = 0
      · subst i; simp
      · simp [hi])

private lemma integralFourComplex_d_zero : integralFourComplex.d 0 1 = fourEmbedding := by
  rw [integralFourComplex, CochainComplex.of_d, if_pos rfl]

private lemma integralFourComplex_d_minusOne : integralFourComplex.d (-1) 0 = 0 := by
  rw [integralFourComplex, CochainComplex.of_d, if_neg (by decide : (-1 : ℤ) ≠ 0)]

private lemma integralFourComplex_outgoing : (integralFourComplex.sc 0).g = fourEmbedding := by
  change integralFourComplex.d 0 ((ComplexShape.up ℤ).next 0) = fourEmbedding
  rw [CochainComplex.next, integralFourComplex_d_zero]

/-- **The original integral complex has zero degree-zero homology.**
For the actual integral complex `K` with sole nonzero differential `d^{0,1}=4`,
the original outgoing map is monic. Its native cycles are the zero kernel, hence
\[
 H^0(K)=0.
\]

Source: derived here from the original four-map's monicity and native cycle/kernel homology maps. -/
lemma integralFourComplex_homology_zero : IsZero (integralFourComplex.homology 0) := by
  letI : Mono (integralFourComplex.sc 0).g := by
    rw [integralFourComplex_outgoing]
    infer_instance
  have hz : IsZero (integralFourComplex.cycles 0) :=
    IsZero.of_iso (isZero_kernel_of_mono (integralFourComplex.sc 0).g)
      (integralFourComplex.sc 0).cyclesIsoKernel
  exact IsZero.of_epi (integralFourComplex.homologyπ 0) hz

local notation "F" => tensorCoefficient
local notation "FK" => (F.mapHomologicalComplex (.up ℤ)).obj integralFourComplex

private lemma mapped_outgoing_zero : (FK.sc 0).g = 0 := by
  change F.map (integralFourComplex.d 0 ((ComplexShape.up ℤ).next 0)) = 0
  rw [CochainComplex.next, integralFourComplex_d_zero, tensor_fourEmbedding_zero]

private lemma mapped_incoming_zero : (FK.sc 0).f = 0 := by
  change F.map (integralFourComplex.d ((ComplexShape.up ℤ).prev 0) 0) = 0
  rw [CochainComplex.prev]
  change F.map (integralFourComplex.d (-1) 0) = 0
  rw [integralFourComplex_d_minusOne, F.map_zero]

/-- **The original nonflat tensor coefficient gives nonzero degree-zero homology.**
For the actual integral `K` above and `F=(-)⊗T`, `T=(ZMod4)^2`, the original
four-map becomes zero. Both adjacent mapped differentials at degree zero are zero,
so the native homology, cycle inclusion, and tensor-unit maps give
\[
 H^0(FK)\simeq T.
\]

Source: derived here from the original tensor-four equation and native zero-differential maps. -/
noncomputable def nonflatMappedFourHomologyIso : FK.homology 0 ≅ T := by
  letI : IsIso (FK.iCycles 0) := ShortComplex.isIso_iCycles _ mapped_outgoing_zero
  letI : IsIso (FK.homologyπ 0) := ShortComplex.isIso_homologyπ _ mapped_incoming_zero
  exact (asIso (FK.homologyπ 0)).symm ≪≫ asIso (FK.iCycles 0) ≪≫ λ_ T

/-- **The actual mapped degree-zero homology is nonzero.**
For the original `K` with differential four and the actual nonflat
`F=(-)⊗(ZMod4)^2`, the native homology Iso retains the nonzero first coordinate:
\[
 H^0(FK)\ne0.
\]

Source: derived here from the actual mapped homology Iso and the unchanged nonzero coefficient. -/
lemma nonflatMappedFour_homology_not_isZero : ¬ IsZero (FK.homology 0) := by
  intro hz
  exact actualTensorCoefficient_not_isZero
    (IsZero.of_iso hz nonflatMappedFourHomologyIso.symm)

/-- **The original coincident smart interval is actually zero.**
For the original integral `K` with `d^{0,1}=4`, its actual coincident cuts at
zero have the native original homology single-complex model. Therefore
\[
 \tau_{\le0}\tau_{\ge0}K=0.
\]

Source: derived here from the actual coincident homology model and the zero original homology. -/
lemma originalCoincidentInterval_isZero :
    IsZero ((integralFourComplex.truncGE 0).truncLE 0) :=
  IsZero.of_iso ((singleFunctor (ModuleCat.{0} ℤ) 0).map_isZero
    integralFourComplex_homology_zero) (coincidentSmartIntervalComplexIso integralFourComplex 0)

/-- **The coefficient image of the original coincident interval remains zero.**
For the same original `K` and additive nonflat `F=(-)⊗(ZMod4)^2`, the
coefficient image of the actual zero original interval is zero:
\[
 F(\tau_{\le0}\tau_{\ge0}K)=0.
\]

Source: derived here by native preservation of zero objects under the additive mapped functor. -/
lemma coefficientOriginalCoincidentInterval_isZero :
    IsZero ((F.mapHomologicalComplex (.up ℤ)).obj
      ((integralFourComplex.truncGE 0).truncLE 0)) :=
  (F.mapHomologicalComplex (.up ℤ)).map_isZero originalCoincidentInterval_isZero

/-- **The coincident interval of the mapped complex is nonzero.**
For original `K` with differential four and actual nonflat `F=(-)⊗(ZMod4)^2`,
the retained native homology comparison identifies the mapped interval's
degree-zero homology with the actual nonzero coefficient homology:
\[
 \tau_{\le0}\tau_{\ge0}(FK)\ne0.
\]

Source: derived here from native interval homology and the actual mapped homology obstruction. -/
lemma nonflatCoincidentInterval_not_isZero : ¬ IsZero ((FK.truncGE 0).truncLE 0) := by
  intro hz
  have hH := (homologyFunctor (ModuleCat.{0} ℤ) (.up ℤ) 0).map_isZero hz
  exact nonflatMappedFour_homology_not_isZero
    (IsZero.of_iso hH (smartIntervalNativeHomologyIso FK 0 0 0 (by lia) (by lia)).symm)

/-- **The actual nonflat coefficient cannot identify the two coincident interval inputs.**
For the original `K` and actual nonflat tensor `F=(-)⊗(ZMod4)^2`, the original
coefficient interval is zero and the interval of the mapped complex is nonzero:
\[
 F(\tau_{\le0}\tau_{\ge0}K)\not\simeq\tau_{\le0}\tau_{\ge0}(FK).
\]
The missing actual local kernel preservation cannot be omitted from the coefficient theorem.

Source: derived here from the two actual zero/nonzero interval conclusions. -/
lemma nonflatCoincidentComparison_no_iso :
    ¬ Nonempty (((F.mapHomologicalComplex (.up ℤ)).obj
      ((integralFourComplex.truncGE 0).truncLE 0)) ≅ ((FK.truncGE 0).truncLE 0)) := by
  rintro ⟨e⟩
  exact nonflatCoincidentInterval_not_isZero
    (IsZero.of_iso coefficientOriginalCoincidentInterval_isZero e.symm)

/-- **Both original cut orders nevertheless commute before applying the coefficient.**
For the same integral `K`, the earned all-cut native interchange gives the
actual isomorphism between its two coincident-cut orders:
\[
 \tau_{\ge0}\tau_{\le0}K\simeq\tau_{\le0}\tau_{\ge0}K.
\]

Source: the new actual all-cut interchange on the unchanged integral source complex. -/
noncomputable def originalCoincidentOrdersIso :
    (integralFourComplex.truncLE 0).truncGE 0 ≅ (integralFourComplex.truncGE 0).truncLE 0 :=
  smartTruncationInterchangeIso integralFourComplex 0 0

/-- **Both actual mapped cut orders still commute for the nonflat image.**
For actual nonflat `F=(-)⊗(ZMod4)^2` and the original integral `K`, apply the
earned all-cut native interchange to the literal mapped complex itself:
\[
 \tau_{\ge0}\tau_{\le0}(FK)\simeq\tau_{\le0}\tau_{\ge0}(FK).
\]

Source: the actual all-cut theorem on the mapped complex; no coefficient exactness is used. -/
noncomputable def nonflatCoincidentOrdersIso :
    (FK.truncLE 0).truncGE 0 ≅ (FK.truncGE 0).truncLE 0 :=
  smartTruncationInterchangeIso FK 0 0

end CategoryTheory.NonflatCoincidentSmartCutObstruction
