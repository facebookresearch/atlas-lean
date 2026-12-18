/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientCubes
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitSmartIntervalComparisons

/-!
# A nonzero smart-interchange path with a genuine noninvertible nonflat coefficient

Retain the original integral unit single complex, interval `[-1,0]`, and
`F=(-)⊗(ZMod4)^2`. The original tensor functor is nonflat, but all four local
interval diagrams are zero-differential diagrams for this actual source. The
two-cut coefficient comparisons and the original all-cut interchange therefore
give a nonzero isomorphic path. Tensoring with the original noninvertible first
projection gives an actual nonzero coefficient transformation, and its original
component participates in the mixed coefficient cube. No global exactness or
homology-preservation premise is added.

Source: the actual original tensor/interval controls and new coefficient
interchange laws; all path and cube consequences are proved here.
-/

@[expose] public section

namespace CategoryTheory.NonflatSmartInterchangeCoefficientCube

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex HomologicalComplex
open NonsplitIntegralHomTensorBoundary NonsplitCorrectSideTruncationComparisons
open NonsplitSmartIntervalComparisons

private abbrev C := ModuleCat.{0} ℤ
private abbrev F : C ⥤ C := tensorCoefficient
private abbrev K := integralSingle

local instance : PreservesLimit (parallelPair ((K.truncGE (-1)).sc 0).g 0) F :=
  preservesKernel_zero' F _ (smartInterval_outgoing_eq_zero K (-1) 0)

local instance : PreservesColimit (parallelPair (K.sc (-1)).f 0) F :=
  preservesCokernel_zero' F _ (smartInterval_incoming_eq_zero K (-1))

local instance : PreservesColimit (parallelPair ((K.truncLE 0).sc (-1)).f 0) F :=
  preservesCokernel_zero' F _ (smartInterval_incoming_eq_zero (K.truncLE 0) (-1))

local instance : PreservesLimit (parallelPair (K.sc 0).g 0) F :=
  preservesKernel_zero' F _ (by
    change K.d 0 ((ComplexShape.up ℤ).next 0) = 0
    rfl)

/-- **The original mixed interval has an actual coefficient/interchange path.**
In `ModuleCat.{0} ℤ`, let `K=ℤ[0]`, `F=(-)⊗T`, `T=(ZMod4)^2`, and use cuts
`a=-1,b=0`. The actual original interchange followed by the local comparison gives
\[
 p=F(z_K)\,w_F:F(\tau_{\ge-1}\tau_{\le0}K)
   \longrightarrow\tau_{\le0}\tau_{\ge-1}(FK).
\]

Source: the new actual all-cut map and locally earned interval coefficient comparison. -/
noncomputable def actualCoefficientPath :
    (F.mapHomologicalComplex (.up ℤ)).obj ((K.truncLE 0).truncGE (-1)) ⟶
      (((F.mapHomologicalComplex (.up ℤ)).obj K).truncGE (-1)).truncLE 0 :=
  (F.mapHomologicalComplex (.up ℤ)).map (smartTruncationInterchange K (-1) 0) ≫
    (smartIntervalCoefficientIso K F (-1) 0).hom

/-- **The nonflat coefficient path is an actual isomorphism on this supported source.**
For the actual `K=ℤ[0]`, nonflat `F=(-)⊗(ZMod4)^2`, and interval `[-1,0]`,
all four literal local preservation diagrams are zero maps. The original path is
\[
 \operatorname{IsIso}(p).
\]

Source: derived here from the all-cut Iso, native functor mapping and actual local diagrams. -/
instance actualCoefficientPath_isIso : IsIso actualCoefficientPath := by
  letI := smartTruncationInterchange_isIso K (-1) 0
  dsimp [actualCoefficientPath]
  infer_instance

/-- **The actual nonflat coefficient path is nonzero.**
For the original `K=ℤ[0]`, actual nonflat `F=(-)⊗(ZMod4)^2`, and interval
`[-1,0]`, the actual target retains the nonzero tensor coefficient. Hence
\[
 p\ne0.
\]

Source: derived here from the actual path Iso and the retained nonzero target interval. -/
lemma actualCoefficientPath_ne_zero : actualCoefficientPath ≠ 0 := by
  intro h
  exact nonflatTensor_targetInterval_not_isZero
    (IsZero.of_epi_eq_zero actualCoefficientPath h)

/-- **The original first projection gives an actual tensor coefficient transformation.**
In `ModuleCat.{0} ℤ`, let `T=(ZMod4)^2`, `P(x,y)=(x,0)`, and `F=(-)⊗T`.
The native right-variable tensor functor gives the original transformation
\[
 \tau_P:F\longrightarrow F,\qquad (\tau_P)_A=A\mathbin{\triangleleft}P.
\]

Source: native tensoring in the original coefficient variable, with the unchanged projection. -/
noncomputable def tensorProjectionCoefficient : F ⟶ F := (tensoringRight C).map P

private lemma tensorProjectionCoefficient_unit :
    ((λ_ T).inv ≫ tensorProjectionCoefficient.app U) ≫ (λ_ T).hom = P := by
  change ((λ_ T).inv ≫ (U ◁ P)) ≫ (λ_ T).hom = P
  rw [← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma originalProjection_ne_zero : P ≠ 0 := by
  intro h
  have he := congrArg (fun f : T ⟶ T => f ((1, 0) : T)) h
  rw [P_apply] at he
  exact (by decide : ((1, 0) : T) ≠ 0) he

private lemma originalProjection_not_isIso : ¬ IsIso P := by
  intro h
  letI := h
  have he : P ((0, 1) : T) = P ((0, 0) : T) := by rw [P_apply, P_apply]
  have hi : Function.Injective P := (ModuleCat.mono_iff_injective P).1 inferInstance
  exact (by decide : ((0, 1) : T) ≠ ((0, 0) : T)) (hi he)

/-- **The actual projection coefficient is nonzero at the integral unit.**
For `F=(-)⊗(ZMod4)^2`, original first projection `P`, and `U=ℤ`, its actual
native tensor coefficient component retains the first nonzero coordinate:
\[
 (\tau_P)_U\ne0.
\]

Source: derived here by the native unit conjugate and the original nonzero projection. -/
lemma tensorProjectionCoefficient_unit_ne_zero : tensorProjectionCoefficient.app U ≠ 0 := by
  intro h
  apply originalProjection_ne_zero
  rw [← tensorProjectionCoefficient_unit, h, comp_zero, zero_comp]

/-- **The actual projection coefficient is not invertible at the integral unit.**
For the same original nonflat tensor functor and actual projection coefficient,
the native unit conjugate kills the nonzero second coordinate. Consequently
\[
 \neg\operatorname{IsIso}((\tau_P)_U).
\]

Source: derived here from the actual native unit comparison and the original
noninjective projection. -/
lemma tensorProjectionCoefficient_unit_not_isIso :
    ¬ IsIso (tensorProjectionCoefficient.app U) := by
  intro h
  letI := h
  apply originalProjection_not_isIso
  rw [← tensorProjectionCoefficient_unit]
  infer_instance

/-- **The original nonflat, noninvertible coefficient satisfies the actual interchange cube.**
For `K=ℤ[0]`, `F=(-)⊗(ZMod4)^2`, cuts `[-1,0]`, and the actual first
projection coefficient `τ_P`, put `A=τ≤0 τ≥-1`, `B=τ≥-1 τ≤0`. Its original component gives
\[
 (\tau_P)_{BK}\,F(z_K)\,w_F=w'_F\,z_{FK}\,A((\tau_P)_K).
\]
The path is nonzero and the coefficient is nonzero but noninvertible, while only
the source's actual zero-map local diagrams are used.

Source: the new mixed coefficient cube on the unchanged original tensor and single input. -/
lemma actualNonflatProjectionCube :
    (tensorProjectionCoefficient.mapHomologicalComplex (.up ℤ)).app
        ((K.truncLE 0).truncGE (-1)) ≫ actualCoefficientPath =
      (smartDualIntervalCoefficientIso K F (-1) 0).hom ≫
        smartTruncationInterchange ((F.mapHomologicalComplex (.up ℤ)).obj K) (-1) 0 ≫
          truncLEMap (truncGEMap
            ((tensorProjectionCoefficient.mapHomologicalComplex (.up ℤ)).app K) (-1)) 0 := by
  exact smartTruncationInterchange_mixed_coefficient_cube K tensorProjectionCoefficient (-1) 0

end CategoryTheory.NonflatSmartInterchangeCoefficientCube
