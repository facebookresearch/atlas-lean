/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourInjectiveCellCoefficientLoss
public import MathlibExtTest.CategoryTheory.Abelian.ModFourInjectiveModelExactFunctorTests
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicKernelObstruction

/-!
# Genuine positive-degree native model classes in the nonflat coefficient kernel

Every original single cocycle from $\mathbb Z/2$ into a native injective model
has zero quotient-tensor readout. The retained original Mod Four self-extension
classes give nonzero native cocycle classes in every positive degree, so this
is genuine class loss. The native kernel quotient and compared-image factor
kill these same original classes, without a model-vanishing premise or a new
Ext comparison factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourPositiveInjectiveModelKernelTests

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonsplitEpicTensorKernel
open MathlibExtTest.ModFourNonsplitTensorAllSources
open MathlibExtTest.ModFourInjectiveCellCoefficientLoss
open MathlibExtTest.ModFourInjectiveModelExactFunctor

private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : T.Additive := by infer_instance
private instance actual_component_epi (X : C) : Epi (quotientTensorCoefficient.app X) :=
  quotientTensorCoefficient_component_epi X

/-- **Every actual original class into a native injective model has zero nonflat quotient readout.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$, quotient source
$M=\mathbb Z/2$, actual $A=R\otimes_R-$, nonflat $T=M\otimes_R-$,
$\alpha=p\otimes-$, arbitrary original $X$, native $I:\operatorname{InjectiveResolution}(X)$,
$n\in\mathbb Z$ and original $x\in H^n\operatorname{Hom}(M[0],I^\bullet)$.
Then $r_{\alpha,M,I,n}(x)=0$. Each native model cell is actually injective,
and every original class has a cocycle representative. No vanishing of the
original group or ambient mapped homology is inferred.

Source: derived here. -/
lemma native_injective_model_all_readouts_zero {X : C} (I : InjectiveResolution X)
    (n : ℤ) (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj M)
      I.cochainComplex n) :
    coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient M
      I.cochainComplex n x = 0 := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  exact injective_cell_quotient_coefficient_readout_zero I.cochainComplex n z

/-- **Every retained positive Mod Four native model class is genuinely nonzero and killed.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, original self-extension
$S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$ and reduction $p$,
put $e_1=[S]$ and $e_{r+2}=[S];e_{r+1}$. Fix an actual native injective
resolution $I$ of $M$ and $n\in\mathbb N$; the retained original
$z_{I,n}=\operatorname{positiveCocycle}(I,n)$ represents $e_{n+1}$ through
the existing native comparison. Its original class is nonzero, while its actual
$\alpha=p\otimes-$ readout in degree $n+1$ is zero. No original outcome is
supplied as a premise.

Source: derived here. -/
lemma positive_native_model_genuine_kernel (I : InjectiveResolution M) (n : ℕ) :
    CohomologyClass.mk (positiveCocycle I n) ≠ 0 ∧
      coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient M
        I.cochainComplex ((n + 1 : ℕ) : ℤ) (.mk (positiveCocycle I n)) = 0 :=
  ⟨positiveCocycle_class_ne_zero I n,
    native_injective_model_all_readouts_zero I _ (.mk (positiveCocycle I n))⟩

/-- **The native original kernel quotient kills the same genuine positive-degree model class.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, the actual self-extension
$S=(M\xrightarrow{i}R\xrightarrow{p}M)$ with $i(1)=2$, reduction $p$,
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$, native $I:\operatorname{InjectiveResolution}(M)$
and $n\in\mathbb N$. Let $z_{I,n}$ be the retained original cocycle for
$e_{n+1}$, and let $\alpha=p\otimes-$ for $A=R\otimes_R-$, $T=M\otimes_R-$.
Its nonzero original class is zero in the native quotient by the actual
$r_{\alpha,M,I,n+1}$ kernel. The preceding actual readout computation proves
this quotient relation without a new Ext factory.

Source: derived here. -/
lemma positive_native_model_kernel_quotient_zero (I : InjectiveResolution M) (n : ℕ) :
    (QuotientAddGroup.mk (CohomologyClass.mk (positiveCocycle I n)) :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj M)
        I.cochainComplex ((n + 1 : ℕ) : ℤ) ⧸
          (coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient M
            I.cochainComplex ((n + 1 : ℕ) : ℤ)).ker) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2
    (native_injective_model_all_readouts_zero I _ (.mk (positiveCocycle I n)))

/-- **The actual epic-source compared-image factor kills every retained positive model class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$, $\alpha=p\otimes-$ and native square
$s:\alpha\to\mathrm{id}_T$, fix $I:\operatorname{InjectiveResolution}(M)$,
$n\in\mathbb N$ and retained original $z_{I,n}$ for
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$, where $S=(M\xrightarrow{i}R\xrightarrow{p}M)$,
$i(1)=2$. The specified native compared-image factor sends its original
quotient class to zero. Actual source epimorphisms and target identity preserve
the same native kernel; the original class remains genuinely nonzero.

Source: derived here. -/
lemma positive_native_model_epic_range_factor_zero (I : InjectiveResolution M) (n : ℕ) :
    coefficientArrow_epic_source_range_factor unitTensorCoefficient T T T
      quotientTensorCoefficient (𝟙 T) quotientTensorSquare M I.cochainComplex
      ((n + 1 : ℕ) : ℤ) (QuotientAddGroup.mk (CohomologyClass.mk (positiveCocycle I n))) = 0 := by
  have hk := nonsplit_tensor_all_source_kernels M I.cochainComplex ((n + 1 : ℕ) : ℤ)
  apply (coefficientArrow_epic_factor_mk_eq_zero_iff unitTensorCoefficient T T T
    quotientTensorCoefficient (𝟙 T) quotientTensorSquare M I.cochainComplex
    ((n + 1 : ℕ) : ℤ) (.mk (positiveCocycle I n))).2
  change CohomologyClass.mk (positiveCocycle I n) ∈
    (coefficientHomologyReadout T T (𝟙 T) M I.cochainComplex ((n + 1 : ℕ) : ℤ)).ker
  rw [← hk]
  exact native_injective_model_all_readouts_zero I _ (.mk (positiveCocycle I n))

end MathlibExtTest.ModFourPositiveInjectiveModelKernelTests
