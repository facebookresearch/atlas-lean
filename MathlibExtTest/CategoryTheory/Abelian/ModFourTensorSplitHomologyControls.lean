/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientMappedHomologyRetracts
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSplitCoefficientArrows
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Actual nonflat tensor homology splits retain a genuine nonmonic projection

Native coefficient inclusion and projection give split homology maps in every
integer degree. The inclusion is monic and the projection is epic, but the latter
is genuinely nonmonic on the independent original zero-differential input. The
nonzero $E_{21}$ coefficient and actual identity homology readout give its kernel.
No exactness or projectivity of the tensor coefficient images is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTensorSplitHomologyControls

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The actual tensor homology inclusion is monic in every integer degree.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M^2$, native nonflat $T=M\otimes_R-$,
$U=V\otimes_R-$, actual $\iota:T\to U$, $\pi:U\to T$ with
$\iota;\pi=\mathrm{id}_T$, arbitrary integer complex $K$ and $n\in\mathbb Z$.
The actual $H^n(\iota_K)$ is monic by the native mapped homology retract.
No mapped-source projectivity or functor exactness is required.

Source: derived here. -/
lemma tensor_inclusion_homology_mono (K : CochainComplex C ℤ) (n : ℤ) :
    Mono (HomologicalComplex.homologyMap
      ((inclusionCoefficient.mapHomologicalComplex (.up ℤ)).app K) n) := by
  let h := coefficientMappedHomologyRetract T U inclusionCoefficient projectionCoefficient
    inclusion_projection_coefficient K n
  change Mono h.i
  infer_instance

/-- **The actual tensor homology projection is epic in every integer degree.**
For $R=\mathbb Z/4$, native nonflat $T,U$, actual coefficient section/retraction,
arbitrary integer complex $K$ and $n\in\mathbb Z$, the native $H^n(\pi_K)$ is
epic. The original inverse equation maps to an actual homology retraction;
no preservation of homology by either tensor functor is assumed.

Source: derived here. -/
lemma tensor_projection_homology_epi (K : CochainComplex C ℤ) (n : ℤ) :
    Epi (HomologicalComplex.homologyMap
      ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app K) n) := by
  let h := coefficientMappedHomologyRetract T U inclusionCoefficient projectionCoefficient
    inclusion_projection_coefficient K n
  change Epi h.r
  infer_instance

private lemma unit_projection : projectionCoefficient.app P ≫ coefficientUnitIso.hom =
    vectorUnitIso.hom ≫ coordinateProjection := by
  change (coordinateProjection ▷ (𝟙_ C)) ≫ (ρ_ M).hom =
    (ρ_ V).hom ≫ coordinateProjection
  exact MonoidalCategory.rightUnitor_naturality coordinateProjection

private lemma unit_B : coefficientB.app P ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ matrixB := by
  change (matrixB ▷ (𝟙_ C)) ≫ (ρ_ V).hom = (ρ_ V).hom ≫ matrixB
  exact MonoidalCategory.rightUnitor_naturality matrixB

private lemma matrix_B_projection_zero : matrixB ≫ coordinateProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma coefficient_B_projection_zero :
    coefficientB.app P ≫ projectionCoefficient.app P = 0 := by
  apply (cancel_mono coefficientUnitIso.hom).1
  rw [Category.assoc, unit_projection, ← Category.assoc, unit_B, Category.assoc,
    matrix_B_projection_zero, comp_zero, zero_comp]

/-- **The actual native homology projection is genuinely nonmonic on the independent input.**
Fix $R=\mathbb Z/4$, free $P=R$, native nonflat $T=M\otimes_R-$ and
$U=(M^2)\otimes_R-$, actual $\pi:U\to T$, original unbounded $Z^n=P,d_Z=0$
and $n\in\mathbb Z$. The actual $H^n(\pi_Z)$ is not monic.
The published nonzero $E_{21}$ coefficient $B_P$ has $B_P;\pi_P=0$;
the actual invertible identity readout carries this to a nonzero homology kernel.
Neither exactness nor projectivity of $UP$ is supplied.

Source: derived here. -/
lemma tensor_projection_homology_not_mono (n : ℤ) :
    ¬ Mono (HomologicalComplex.homologyMap
      ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n) := by
  intro h
  letI := h
  have hn := singleSourceHomologyComparison_mapped_natTrans U T P zeroComplex n
    projectionCoefficient (identityClass n)
  have hz : (coefficientB.app P ≫ mappedIdentityHomology n) ≫
      HomologicalComplex.homologyMap
        ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n = 0 := by
    rw [Category.assoc, hn, ← Category.assoc, coefficient_B_projection_zero, zero_comp]
  have hb : coefficientB.app P ≫ mappedIdentityHomology n = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap
      ((projectionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n)).1
      (by simpa only [zero_comp] using hz)
  letI : IsIso (mappedIdentityHomology n) := mappedIdentityHomology_isIso n
  have hB : coefficientB.app P = 0 :=
    (cancel_mono (mappedIdentityHomology n)).1 (by simpa only [zero_comp] using hb)
  exact coefficientB_component_ne_zero hB

end MathlibExtTest.ModFourTensorSplitHomologyControls
