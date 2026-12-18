/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowSplitKernelComparison
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorCoefficientMatrixTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonprojectiveHomologyComparisonTests
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Actual nonexact split coefficient arrows compare kernels without original reflection

The genuine mod-four quotient modules give native tensor functors with one and two
mod-two coordinates. Original inclusion and projection provide an actual natural
section/retraction between the two coefficient arrows. Their readout kernels agree
on every original class, with no exactness or source-projectivity hypothesis.
The original nonprojective-source inclusion class in the exact double complex is
nonzero, while its actual mapped incoming cycle vanishes under the one-coordinate
tensor functor. Both compared readouts therefore kill it, showing the limit of
structural kernel comparison without exact faithful original reflection.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonexactSplitCoefficientArrows

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonprojectiveHomologyComparison

/-- **The actual one-coordinate nonflat tensor coefficient is fixed.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action and
$C=\operatorname{ModuleCat}^{0}_R$. Put $T=M\otimes_R-$, the published native
one-coordinate tensor functor. Its genuine nonexactness is a retained original control.

Source: derived here. -/
abbrev T : C ⥤ C := tensorCoefficient

/-- **The actual two-coordinate nonflat tensor coefficient is fixed.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with quotient action and
$V=M\times M$, put $U=V\otimes_R-$ in $C=\operatorname{ModuleCat}^{0}_R$.
This is the published native two-coordinate tensor coefficient, without an
exactness or mapped-projectivity premise.

Source: derived here. -/
abbrev U : C ⥤ C := tensorVectorCoefficient

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The original coefficient module inclusion has its literal first coordinate.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with quotient action and $V=M\times M$.
The actual $R$-linear $j:M\to V$ sends $x$ to $(x,0)$.
It uses native linear-map product and the existing bundled quotient modules.

Source: derived here. -/
def coordinateInclusion : M ⟶ V :=
  ModuleCat.ofHom ((LinearMap.id : M →ₗ[R] M).prod (0 : M →ₗ[R] M))

/-- **The actual original coefficient module projection retains the first coordinate.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with quotient action and $V=M\times M$,
the native $R$-linear $q:V\to M$ sends $(x,y)$ to $x$.
This is the actual linear-map first projection, not a supplied splitting outcome.

Source: derived here. -/
def coordinateProjection : V ⟶ M := ModuleCat.ofHom (LinearMap.fst R M M)

/-- **The original coordinate section and projection have their native inverse equation.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, $V=M\times M$, actual
$j(x)=(x,0)$ and $q(x,y)=x$. Then $j;q=\mathrm{id}_M$ by the literal native
coordinate maps. This earns the natural coefficient inverse equation below.

Source: derived here. -/
lemma coordinate_section_projection : coordinateInclusion ≫ coordinateProjection = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual tensor coefficient projection is the native natural transformation.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M\times M$, $T=M\otimes_R-$ and
$U=V\otimes_R-$, let $\pi:U\to T$ be native tensoring of the actual projection
$q:V\to M$. Its component is $q\otimes\mathrm{id}_X$ at the original module $X$.

Source: derived here. -/
def projectionCoefficient : U ⟶ T := (tensoringLeft C).map coordinateProjection

/-- **The actual tensor coefficient inclusion is native and natural.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M\times M$, $T=M\otimes_R-$ and
$U=V\otimes_R-$. The native $\iota:T\to U$ is tensoring of $j(x)=(x,0)$,
with component $j\otimes\mathrm{id}_X$ at each original module $X$.

Source: derived here. -/
def inclusionCoefficient : T ⟶ U := (tensoringLeft C).map coordinateInclusion

/-- **The two actual tensor coefficient maps have the earned natural inverse equation.**
For $R=\mathbb Z/4$, quotient $M$, vector $V=M\times M$, tensor coefficients
$T,U$ and the original coordinate maps, $\iota;\pi=\mathrm{id}_T$.
Native functoriality maps $j;q=\mathrm{id}_M$, earning the natural splitting.

Source: derived here. -/
lemma inclusion_projection_coefficient : inclusionCoefficient ≫ projectionCoefficient = 𝟙 T := by
  rw [inclusionCoefficient, projectionCoefficient, ← Functor.map_comp,
    coordinate_section_projection, Functor.map_id]

/-- **The actual coefficient-arrow square has split source and target components.**
Fix $R=\mathbb Z/4$, native nonflat tensor coefficients $T,U$, projection
$\pi:U\to T$ and inclusion $\iota:T\to U$.
The actual $s:\operatorname{Arrow.mk}\pi\to\operatorname{Arrow.mk}\iota$ has
$s_L=\pi$ and $s_R=\iota$, with the native structural square $\pi;\iota=\pi;\iota$.
The preceding natural inverse equation supplies both its required split components.

Source: derived here. -/
def splitCoefficientSquare : Arrow.mk projectionCoefficient ⟶ Arrow.mk inclusionCoefficient :=
  Arrow.homMk projectionCoefficient inclusionCoefficient rfl

/-- **The two genuine nonexact readout kernels agree on every original class.**
For $R=\mathbb Z/4$, quotient tensor coefficients $T,U$ and actual split square
$s:\pi\to\iota$, fix arbitrary original module $Q$, integer complex $K$,
$n\in\mathbb Z$ and class $x\in H^n\operatorname{Hom}(Q[0],K)$.
Then $r_{\pi,Q,K,n}(x)=0\iff r_{\iota,Q,K,n}(x)=0$.
The native natural section/retraction earns the comparison without exactness,
fullness or projectivity of $Q$ or its coefficient images.

Source: derived here. -/
lemma split_nonexact_readout_kernels (Q : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) K n) :
    coefficientHomologyReadout U T projectionCoefficient Q K n x = 0 ↔
      coefficientHomologyReadout T U inclusionCoefficient Q K n x = 0 :=
  coefficientHomologyReadout_split_arrow_zero_iff U T T U
    projectionCoefficient inclusionCoefficient splitCoefficientSquare
    inclusionCoefficient projectionCoefficient
    inclusion_projection_coefficient inclusion_projection_coefficient Q K n x

private lemma quotient_inclusion_product : p ≫ i = double := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : ((x.val : ℤ) : R) = x := by
    simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val x
  rw [← hx, double_apply]
  change doubleAdd (p ((x.val : ℤ) : R)) = (2 : R) * ((x.val : ℤ) : R)
  rw [p_intCast, doubleAdd_intCast]

private lemma tensor_original_inclusion_zero : T.map i = 0 := by
  letI : Epi (T.map p) := by infer_instance
  apply (cancel_epi (T.map p)).1
  rw [← T.map_comp, quotient_inclusion_product, tensor_double_zero, comp_zero]

private lemma mapped_nonprojective_class_zero (n : ℤ) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M)
        (CohomologyClass.mapFunctorAddHom T (nonprojectiveClass n)) = 0 := by
  rw [nonprojectiveClass, mappedSingleClass_native_representative]
  simp only [tensor_original_inclusion_zero, Cocycle.fromSingleMk_zero, CohomologyClass.mk_zero]

/-- **The actual split kernel comparison does not reflect a genuine original nonzero class.**
Fix $R=\mathbb Z/4$, nonprojective quotient $M=\mathbb Z/2$, original exact
unbounded $K^n=R,d_K=2$ and $n\in\mathbb Z$. The published native class
$z_n=[i]\in H^n\operatorname{Hom}(M[0],K)$ is nonzero, while both actual
$r_\pi(z_n)$ and $r_\iota(z_n)$ vanish.
Native tensoring kills the original inclusion $i(1)=2$, and the split square
compares the kernels; no original class reflection is inferred.

Source: derived here. -/
lemma split_nonexact_kills_genuine_class (n : ℤ) :
    nonprojectiveClass n ≠ 0 ∧
      coefficientHomologyReadout U T projectionCoefficient M doubleComplex n
        (nonprojectiveClass n) = 0 ∧
      coefficientHomologyReadout T U inclusionCoefficient M doubleComplex n
        (nonprojectiveClass n) = 0 := by
  have hi : coefficientHomologyReadout T U inclusionCoefficient M doubleComplex n
      (nonprojectiveClass n) = 0 := by
    change singleSourceHomologyComparison (T.obj M)
        ((T.mapHomologicalComplex (.up ℤ)).obj doubleComplex) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M)
          (CohomologyClass.mapFunctorAddHom T (nonprojectiveClass n))) ≫
        HomologicalComplex.homologyMap
          ((inclusionCoefficient.mapHomologicalComplex (.up ℤ)).app doubleComplex) n = 0
    rw [mapped_nonprojective_class_zero, map_zero, zero_comp]
  exact ⟨nonprojectiveClass_ne_zero n,
    (split_nonexact_readout_kernels M doubleComplex n (nonprojectiveClass n)).2 hi, hi⟩

end MathlibExtTest.ModFourNonexactSplitCoefficientArrows
