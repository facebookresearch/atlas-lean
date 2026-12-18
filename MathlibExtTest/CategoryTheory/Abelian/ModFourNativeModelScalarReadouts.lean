/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourRestrictedScalarEndEigenvalues
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNativeRestrictedInjectiveModels

/-!
# Actual native injective models retain the odd scalar distinction on the original unit

The original mod-four single-source unit has a nonzero doubled class. Native
quasi-isomorphism of the chosen injective augmentation retains it. The actual
coefficient endomorphism three moves this unit readout, distinguishing it from one
in ordinary homology. The published native comparison with the presentation-built
injective resolution gives the same eigenspace criterion and the same nonfixed
readout. No mapped injectivity, projectivity or new Ext comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNativeModelScalarReadouts

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourRestrictedScalarEndEigenvalues
open MathlibExtTest.ModFourNativeRestrictedInjectiveModels

abbrev D := ModuleCat.{0} ℤ
abbrev ρ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)
private abbrev S := (CochainComplex.singleFunctor C 0).obj P
private abbrev ε : S.X 0 ≅ P := HomologicalComplex.singleObjXSelf (.up ℤ) 0 P
private instance : ρ.Additive := by infer_instance
private instance : ρ.Faithful := by infer_instance
private instance : PreservesFiniteLimits ρ := by infer_instance
private instance : PreservesFiniteColimits ρ := by infer_instance
private instance : Projective P := by infer_instance

/-- **The original native single unit has a genuinely nonzero doubled class.**
Fix $R=\mathbb Z/4$, free $P=R$, native $S=P[0]$ and $\varepsilon:S^0\cong P$.
For the published original unit $u=[\varepsilon^{-1}]\in H^0\operatorname{Hom}(P[0],S)$,
one has $2u\ne0$. A native incoming primitive would have differential
$2\varepsilon^{-1}$, but every differential of $S$ is zero. Composition with
$\varepsilon$ and evaluation at $1\in R$ contradict the nonzero original two.

Source: derived here. -/
lemma single_unit_twice_ne_zero : (2 : ℤ) • singleUnitClass ≠ 0 := by
  intro h
  have hz : CohomologyClass.mk
      (Cocycle.fromSingleMk (K := S) ((2 : ℤ) • ε.inv) (zero_add 0) 1 rfl
        (by rw [HomologicalComplex.single_obj_d, comp_zero])) = 0 := by
    simpa only [singleUnitClass, ← CohomologyClass.mk_smul,
      ← Cocycle.fromSingleMk_smul] using h
  have hb := (CohomologyClass.mk_eq_zero_iff _).1 hz
  obtain ⟨b, hb⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff (K := S)
    ((2 : ℤ) • ε.inv) (zero_add 0) 1 rfl
    (by rw [HomologicalComplex.single_obj_d, comp_zero]) (-1) (by norm_num)).1 hb
  rw [HomologicalComplex.single_obj_d, comp_zero] at hb
  have hi := congrArg (fun f : P ⟶ S.X 0 => f ≫ ε.hom) hb
  rw [zero_comp, zsmul_comp, ε.inv_hom_id] at hi
  have hv := congrArg (fun f : P ⟶ P => f (1 : R)) hi
  change (0 : R) = (2 : R) at hv
  exact (by decide : (0 : R) ≠ 2) hv

/-- **The actual chosen native model retains the nonzero doubled unit class.**
For $R=\mathbb Z/4$, free projective $P=R$, native $S=P[0]$, original nonzero
$2u$, chosen native injective resolution $I$ and integer scalar restriction
$\rho$, the published $u_I=(\iota_I)_*u$ satisfies $2u_I\ne0$.
Native augmentation quasi-isomorphism and the actual coefficient-model readout
reflect the original class, while the integer module $\rho P$ is nonprojective.

Source: derived here. -/
lemma chosen_unit_twice_ne_zero : (2 : ℤ) • chosenUnitClass ≠ 0 := by
  intro h
  have hp : CohomologyClass.postcompAddHom chosenResolution.ι'
      ((2 : ℤ) • singleUnitClass) = 0 := by
    rw [map_zsmul]
    exact h
  have hr : coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0
      (CohomologyClass.postcompAddHom chosenResolution.ι'
        ((2 : ℤ) • singleUnitClass)) = 0 := by rw [hp, map_zero]
  exact single_unit_twice_ne_zero
    ((coefficientHomologyReadout_model_reflects_zero ρ ρ (𝟙 ρ) P chosenResolution.ι' 0
      ((2 : ℤ) • singleUnitClass)).1 hr)

private lemma chosen_odd_moves : (3 : ℤ) • chosenUnitClass ≠ chosenUnitClass := by
  intro h
  have hz : (2 : ℤ) • chosenUnitClass = 0 := by
    calc
      _ = (3 : ℤ) • chosenUnitClass - chosenUnitClass := by
        rw [show (2 : ℤ) = 3 - 1 by norm_num, sub_zsmul, one_zsmul]
      _ = 0 := by rw [h, sub_self]
  exact chosen_unit_twice_ne_zero hz

/-- **The odd scalar moves the actual chosen-model unit homology readout.**
Fix $R=\mathbb Z/4$, free $P=R$, chosen native injective resolution $I$,
published original $u_I$, integer scalar restriction $\rho$ and native scalar
arrow $a_3$. Then $r_{\mathrm{id}_\rho,P,I_{\mathbb Z},0}(u_I)$ is not fixed by
$H^0(((a_3)_R)_{I_{\mathbb Z}})$. The actual original relation $3u_I\ne u_I$
is reflected by the coefficient eigenvalue criterion. No mapped-model injectivity
or projectivity is asserted.

Source: derived here. -/
lemma chosen_native_odd_readout_moved :
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0 chosenUnitClass ≫
        HomologicalComplex.homologyMap
          (((scalarArrow 3).asHom.right.mapHomologicalComplex (.up ℤ)).app
            chosenResolution.cochainComplex) 0 ≠
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0 chosenUnitClass := by
  intro h
  have hs := (coefficientHomologyReadout_arrowEnd_eigenvalue_iff ρ ρ (𝟙 ρ) P
    chosenResolution.cochainComplex 0 (scalarArrow 3) ((3 : ℤ) • 𝟙 P)
    (scalarArrow_original_component 3) 1 chosenUnitClass).1
      (by simpa only [one_zsmul] using h)
  rw [singleSourceClass_precomp_integer_identity, one_zsmul] at hs
  exact chosen_odd_moves hs

/-- **The actual native model comparison gives the same odd eigenspace condition.**
For $R=\mathbb Z/4$, free $P=R$, chosen and presentation-built native injective
resolutions $I,J$, their actual native descent $v$, original $u_I$, integer
restriction $\rho$ and scalar arrow $a_3$, the compared readout of
$v.\mathrm{hom}'_*u_I$ is fixed by its target scalar-three homology map if and
only if the original chosen-model readout is fixed. Native model augmentations
earn the comparison; both readouts are in degree zero.

Source: derived here. -/
lemma native_model_odd_eigenspace_equiv :
    (coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass) ≫
        HomologicalComplex.homologyMap
          (((scalarArrow 3).asHom.right.mapHomologicalComplex (.up ℤ)).app
            underResolution.cochainComplex) 0 =
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass)) ↔
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0 chosenUnitClass ≫
        HomologicalComplex.homologyMap
          (((scalarArrow 3).asHom.right.mapHomologicalComplex (.up ℤ)).app
            chosenResolution.cochainComplex) 0 =
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P chosenResolution.cochainComplex 0 chosenUnitClass := by
  simpa only [one_zsmul] using
    coefficientHomologyReadout_arrowEnd_nativeInjective_eigenvalue_iff ρ ρ (𝟙 ρ) P
      chosenResolution underResolution nativeChosenUnderMap 0 (scalarArrow 3)
      ((3 : ℤ) • 𝟙 P) (scalarArrow_original_component 3) 1 chosenUnitClass

/-- **The compared native model retains the nonfixed actual odd unit readout.**
Fix $R=\mathbb Z/4$, free $P=R$, native models $I,J$, actual descent $v$,
original chosen unit $u_I$, integer scalar restriction $\rho$ and scalar arrow $a_3$.
The actual compared degree-zero readout of $v.\mathrm{hom}'_*u_I$ is not fixed
by its scalar-three target homology map. The native eigenspace equivalence retains
the original distinction between three and one without a new comparison factory.

Source: derived here. -/
lemma compared_native_odd_readout_moved :
    coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass) ≫
        HomologicalComplex.homologyMap
          (((scalarArrow 3).asHom.right.mapHomologicalComplex (.up ℤ)).app
            underResolution.cochainComplex) 0 ≠
      coefficientHomologyReadout ρ ρ (𝟙 ρ) P underResolution.cochainComplex 0
        (CohomologyClass.postcompAddHom nativeChosenUnderMap.hom' chosenUnitClass) := by
  intro h
  exact chosen_native_odd_readout_moved (native_model_odd_eigenspace_equiv.1 h)

end MathlibExtTest.ModFourNativeModelScalarReadouts
