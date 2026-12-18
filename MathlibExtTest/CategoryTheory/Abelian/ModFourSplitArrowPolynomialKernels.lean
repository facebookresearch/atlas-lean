/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSplitCoefficientArrows

/-!
# Actual nonexact tensor split squares retain finite-polynomial readout kernels

The actual tensor projection and inclusion define a native projector on the
two-coordinate functor. Its paired coefficient-arrow endomorphisms are intertwined
by the native split square. Their finite-polynomial readout kernels therefore
agree without exactness, fullness or original-source projectivity. The actual
inclusion-arrow readout is fixed by the projector, giving a difference-polynomial
kernel on every original class. This is an earned image property, not an assertion
that the projector is the identity on all mapped homology.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourSplitArrowPolynomialKernels

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The actual split coefficient maps define the native first-coordinate projector.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M^2$, nonflat tensor functors
$T=M\otimes_R-$ and $U=V\otimes_R-$, and actual $\pi:U\to T$, $\iota:T\to U$
with $\iota;\pi=\mathrm{id}_T$. Put $p=\pi;\iota:U\to U$.
This is the actual natural coordinate projector, without an invertibility premise.

Source: derived here. -/
def projectorCoefficient : U ⟶ U := projectionCoefficient ≫ inclusionCoefficient

/-- **The actual coefficient projector is idempotent.**
For $R=\mathbb Z/4$, native tensor coefficients $T,U$ and actual coordinate
maps $\pi,\iota$ with $\iota;\pi=\mathrm{id}_T$, the native
$p=\pi;\iota$ satisfies $p;p=p$. The original natural inverse equation supplies
the idempotence, without a projected-image isomorphism assumption.

Source: derived here. -/
lemma projectorCoefficient_idempotent :
    projectorCoefficient ≫ projectorCoefficient = projectorCoefficient := by
  change (projectionCoefficient ≫ inclusionCoefficient) ≫
    (projectionCoefficient ≫ inclusionCoefficient) = projectionCoefficient ≫ inclusionCoefficient
  rw [Category.assoc,
    ← Category.assoc inclusionCoefficient projectionCoefficient inclusionCoefficient,
    inclusion_projection_coefficient, Category.id_comp]

/-- **The projector and identity define an actual endomorphism of the projection arrow.**
Fix $R=\mathbb Z/4$, native nonflat $T,U$, actual $\pi:U\to T$, $\iota:T\to U$
and $p=\pi;\iota$. The native $a\in\operatorname{End}(\operatorname{Arrow.mk}\pi)$
has components $a_L=p$, $a_R=\mathrm{id}_T$. Its structural square
$p;\pi=\pi$ follows from the actual natural splitting $\iota;\pi=\mathrm{id}_T$.

Source: derived here. -/
def projectionArrowEnd : End (Arrow.mk projectionCoefficient) :=
  End.of (Arrow.homMk projectorCoefficient (𝟙 T)
    (by simp only [projectorCoefficient, Category.assoc,
      inclusion_projection_coefficient, Category.comp_id]))

/-- **The identity and projector define an actual endomorphism of the inclusion arrow.**
For $R=\mathbb Z/4$, native nonflat $T,U$, actual $\pi,\iota$ and
$p=\pi;\iota$, the native $b\in\operatorname{End}(\operatorname{Arrow.mk}\iota)$
has $b_L=\mathrm{id}_T$, $b_R=p$. The structural square
$\iota;p=\iota$ uses the actual natural inverse equation.

Source: derived here. -/
def inclusionArrowEnd : End (Arrow.mk inclusionCoefficient) :=
  End.of (Arrow.homMk (𝟙 T) projectorCoefficient
    (by simp only [projectorCoefficient, ← Category.assoc,
      inclusion_projection_coefficient, Category.id_comp]))

/-- **The actual split coefficient-arrow square intertwines the two native endomorphisms.**
Fix $R=\mathbb Z/4$, native $T,U$, actual split square $s:\pi\to\iota$ with
$s_L=\pi$, $s_R=\iota$, and the preceding $a=(p,\mathrm{id}_T)$,
$b=(\mathrm{id}_T,p)$. Then $a;s=s;b$ as native arrow morphisms.
Both component equations are consequences of the original natural splitting.

Source: derived here. -/
lemma actual_split_end_intertwiner :
    projectionArrowEnd.asHom ≫ splitCoefficientSquare =
      splitCoefficientSquare ≫ inclusionArrowEnd.asHom := by
  apply Arrow.hom_ext
  · change projectorCoefficient ≫ projectionCoefficient = projectionCoefficient ≫ 𝟙 T
    simp only [projectorCoefficient, Category.assoc,
      inclusion_projection_coefficient, Category.comp_id]
  · change 𝟙 T ≫ inclusionCoefficient = inclusionCoefficient ≫ projectorCoefficient
    simp only [projectorCoefficient, ← Category.assoc,
      inclusion_projection_coefficient, Category.id_comp]

/-- **The actual nonexact split square compares every finite signed polynomial kernel.**
For $R=\mathbb Z/4$, native nonflat $T,U$, actual $\pi,\iota$, split square
$s$ and native endomorphisms $a,b$, fix arbitrary original $Q$, integer complex
$K$, $n\in\mathbb Z$, finite $A\subset\mathbb N$, integer weights $c$ and
original class $x$. Let $T_a=H^n(a_R(K))$, $T_b=H^n(b_R(K))$.
Then $r_\pi(x);\sum_{i\in A}c_iT_a^i=0$ if and only if
$r_\iota(x);\sum_{i\in A}c_iT_b^i=0$.
The actual native inverse and intertwining equations supply the comparison.

Source: derived here. -/
lemma actual_split_polynomial_kernels (Q : C) (K : CochainComplex C ℤ) (n : ℤ)
    (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) K n) :
    coefficientHomologyReadout U T projectionCoefficient Q K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((projectionArrowEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)
        = 0 ↔
      coefficientHomologyReadout T U inclusionCoefficient Q K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((inclusionArrowEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)
        = 0 :=
  coefficientHomologyReadout_split_arrow_polynomial_zero_iff U T T U
    projectionCoefficient inclusionCoefficient splitCoefficientSquare
    projectionArrowEnd inclusionArrowEnd actual_split_end_intertwiner
    inclusionCoefficient projectionCoefficient inclusion_projection_coefficient
    inclusion_projection_coefficient Q K n A c x

/-- **The actual inclusion-arrow readout is fixed by the native coefficient projector.**
Fix $R=\mathbb Z/4$, native nonflat $T,U$, actual $\pi,\iota$, projector
$p=\pi;\iota$, arbitrary original $Q$, integer complex $K$, $n\in\mathbb Z$
and original class $x$. Then $r_\iota(x);H^n(p_K)=r_\iota(x)$.
The original identity $\iota;p=\iota$ and native homology functoriality give the
equality without exactness, source projectivity or identity of $p$ on all homology.

Source: derived here. -/
lemma inclusion_readout_fixed_by_projector (Q : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) K n) :
    coefficientHomologyReadout T U inclusionCoefficient Q K n x ≫
        HomologicalComplex.homologyMap
          ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app K) n =
      coefficientHomologyReadout T U inclusionCoefficient Q K n x := by
  have hp : inclusionCoefficient ≫ projectorCoefficient = inclusionCoefficient := by
    simp only [projectorCoefficient, ← Category.assoc,
      inclusion_projection_coefficient, Category.id_comp]
  have hK := congrArg (fun θ : T ⟶ U => (θ.mapHomologicalComplex (.up ℤ)).app K) hp
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hK
  have hH := congrArg (fun f : (T.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (U.mapHomologicalComplex (.up ℤ)).obj K => HomologicalComplex.homologyMap f n) hK
  simp only [HomologicalComplex.homologyMap_comp] at hH
  change (_ ≫ HomologicalComplex.homologyMap
      ((inclusionCoefficient.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      HomologicalComplex.homologyMap
        ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app K) n = _
  rw [Category.assoc, hH]

/-- **The native difference polynomial kills the actual inclusion readout image.**
For $R=\mathbb Z/4$, native nonflat $T,U$, actual $\pi,\iota$, native
$p=\pi;\iota$, arbitrary original $Q$, integer complex $K$, $n\in\mathbb Z$
and class $x$, $r_\iota(x);(H^n(p_K)-\mathrm{id})=0$.
This is the actual difference-polynomial image kernel obtained from the preceding
fixed-readout law, without an expected lift or projector-isomorphism premise.

Source: derived here. -/
lemma inclusion_readout_projector_difference_zero (Q : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) K n) :
    coefficientHomologyReadout T U inclusionCoefficient Q K n x ≫
        (HomologicalComplex.homologyMap
          ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app K) n - 𝟙 _) = 0 := by
  rw [comp_sub, inclusion_readout_fixed_by_projector, Category.comp_id, sub_self]

end MathlibExtTest.ModFourSplitArrowPolynomialKernels
