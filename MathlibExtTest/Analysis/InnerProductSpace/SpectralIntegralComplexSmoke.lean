/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure.IntegralRepresentation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Tactic.NormNum

/-!
# A complex spectral integral on two atoms

The coordinate PVM on the canonical Hilbert space `WithLp 2 (ℂ × ℂ)` integrates the
values `(i,2)` to the diagonal operator `(u,v) ↦ (iu,2v)`. Its adjoint has first
coefficient `-i`. The first indicator and a nonreal scalar coefficient check the
projection formula and the inner-product argument order.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace
open MathlibExt.MeasureTheory.Function

namespace MathlibExtTest.SpectralIntegralComplex

private abbrev H := WithLp 2 (ℂ × ℂ)
private instance : MeasurableSpace (Fin 2) := ⊤

private def pairMap (A B : ℂ →L[ℂ] ℂ) : H →L[ℂ] H :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm : ℂ × ℂ →L[ℂ] H) ∘L
    (A.comp (WithLp.fstL 2 ℂ ℂ ℂ)).prod (B.comp (WithLp.sndL 2 ℂ ℂ ℂ))

private theorem pairMap_apply (A B : ℂ →L[ℂ] ℂ) (x : H) :
    pairMap A B x = WithLp.toLp 2 (A x.fst, B x.snd) := rfl

private theorem pairMap_mul (A₁ A₂ B₁ B₂ : ℂ →L[ℂ] ℂ) :
    pairMap (A₁ * A₂) (B₁ * B₂) = pairMap A₁ B₁ * pairMap A₂ B₂ := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
  rfl

private theorem pairMap_adjoint (A B : ℂ →L[ℂ] ℂ) :
    (pairMap A B).adjoint = pairMap A.adjoint B.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro y x
  change ⟪A.adjoint y.fst, x.fst⟫_ℂ + ⟪B.adjoint y.snd, x.snd⟫_ℂ =
    ⟪y.fst, A x.fst⟫_ℂ + ⟪y.snd, B x.snd⟫_ℂ
  exact congrArg₂ (· + ·)
    (ContinuousLinearMap.adjoint_inner_left A x.fst y.fst)
    (ContinuousLinearMap.adjoint_inner_left B x.snd y.snd)

private theorem pairMap_isStarProjection (A B : ℂ →L[ℂ] ℂ)
    (hA : IsStarProjection A) (hB : IsStarProjection B) :
    IsStarProjection (pairMap A B) := by
  constructor
  · change pairMap A B * pairMap A B = pairMap A B
    rw [← pairMap_mul]
    exact congrArg₂ pairMap hA.isIdempotentElem hB.isIdempotentElem
  · change (pairMap A B).adjoint = pairMap A B
    rw [pairMap_adjoint]
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      congrArg₂ pairMap hA.isSelfAdjoint.star_eq hB.isSelfAdjoint.star_eq

private def firstDirac : ProjectionValuedMeasure (Fin 2) ℂ :=
  ProjectionValuedMeasure.dirac 0

private def secondDirac : ProjectionValuedMeasure (Fin 2) ℂ :=
  ProjectionValuedMeasure.dirac 1

private def twoAtom : ProjectionValuedMeasure (Fin 2) H where
  toFun s := pairMap (firstDirac s) (secondDirac s)
  not_measurable' := by
    intro s hs
    exact (hs MeasurableSpace.measurableSet_top).elim
  projection' := fun s _ ↦
    pairMap_isStarProjection _ _ (firstDirac.isStarProjection s)
      (secondDirac.isStarProjection s)
  empty' := by
    apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
    change (firstDirac ∅ x.fst, secondDirac ∅ x.snd) = (0, 0)
    simp
  univ' := by
    apply ContinuousLinearMap.ext
    intro x
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
    change (firstDirac univ x.fst, secondDirac univ x.snd) = (x.fst, x.snd)
    simp
  inter' := by
    intro s hs t ht
    change pairMap (firstDirac (s ∩ t)) (secondDirac (s ∩ t)) =
      pairMap (firstDirac s) (secondDirac s) * pairMap (firstDirac t) (secondDirac t)
    rw [firstDirac.inter s hs t ht, secondDirac.inter s hs t ht, pairMap_mul]
  m_iUnion' := by
    intro s hs hdisj x
    exact ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm :
      ℂ × ℂ →L[ℂ] H).hasSum
        ((firstDirac.m_iUnion s hs hdisj x.fst).prodMk
          (secondDirac.m_iUnion s hs hdisj x.snd))

private theorem twoAtom_first : twoAtom ({0} : Set (Fin 2)) = pairMap 1 0 := by
  change pairMap (firstDirac {0}) (secondDirac {0}) = pairMap 1 0
  have h₀ : firstDirac {0} = 1 :=
    ProjectionValuedMeasure.dirac_apply_of_mem (0 : Fin 2)
      MeasurableSpace.measurableSet_top (by simp)
  have h₁ : secondDirac {0} = 0 :=
    ProjectionValuedMeasure.dirac_apply_of_not_mem (1 : Fin 2) (by norm_num)
  rw [h₀, h₁]

private theorem twoAtom_second : twoAtom ({1} : Set (Fin 2)) = pairMap 0 1 := by
  change pairMap (firstDirac {1}) (secondDirac {1}) = pairMap 0 1
  have h₀ : firstDirac {1} = 0 :=
    ProjectionValuedMeasure.dirac_apply_of_not_mem (0 : Fin 2) (by norm_num)
  have h₁ : secondDirac {1} = 1 :=
    ProjectionValuedMeasure.dirac_apply_of_mem (1 : Fin 2)
      MeasurableSpace.measurableSet_top (by simp)
  rw [h₀, h₁]

private def twoValues (c d : ℂ) : BoundedMeasurableFunction (Fin 2) :=
  BoundedMeasurableFunction.indicatorConst {0} MeasurableSpace.measurableSet_top c +
    BoundedMeasurableFunction.indicatorConst {1} MeasurableSpace.measurableSet_top d

private theorem integral_twoValues (c d u v : ℂ) :
    twoAtom.spectralIntegral (twoValues c d) (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (c * u, d * v) := by
  rw [twoValues, ProjectionValuedMeasure.spectralIntegral_add,
    ProjectionValuedMeasure.spectralIntegral_indicatorConst,
    ProjectionValuedMeasure.spectralIntegral_indicatorConst, twoAtom_first, twoAtom_second]
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective
  change (c * u + d * 0, c * 0 + d * v) = (c * u, d * v)
  simp

private theorem star_twoValues (c d : ℂ) :
    star (twoValues c d) = twoValues (star c) (star d) := by
  apply Subtype.ext
  apply lp.ext
  funext x
  change star (twoValues c d x) = twoValues (star c) (star d) x
  by_cases h₀ : x ∈ ({0} : Set (Fin 2)) <;>
    by_cases h₁ : x ∈ ({1} : Set (Fin 2)) <;>
      simp [twoValues, BoundedMeasurableFunction.indicatorConst_apply, h₀, h₁]

example : twoValues Complex.I 2 0 = Complex.I ∧ twoValues Complex.I 2 1 = 2 := by
  norm_num [twoValues, BoundedMeasurableFunction.indicatorConst_apply]

example (u v : ℂ) :
    twoAtom.spectralIntegral (twoValues Complex.I 2) (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (Complex.I * u, 2 * v) :=
  integral_twoValues Complex.I 2 u v

example (u v : ℂ) :
    (twoAtom.spectralIntegral (twoValues Complex.I 2)).adjoint (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (-Complex.I * u, 2 * v) := by
  rw [← ContinuousLinearMap.star_eq_adjoint,
    ← ProjectionValuedMeasure.spectralIntegral_star, star_twoValues]
  simpa using integral_twoValues (star Complex.I) (star (2 : ℂ)) u v

example :
    twoAtom.spectralIntegral
      (BoundedMeasurableFunction.indicator {0} MeasurableSpace.measurableSet_top) =
        pairMap 1 0 := by
  rw [ProjectionValuedMeasure.spectralIntegral_indicator, twoAtom_first]

example :
    twoAtom.scalarMeasure
      (Complex.I • WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)))
      (WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))) {0} = Complex.I := by
  rw [ProjectionValuedMeasure.scalarMeasure_apply, twoAtom_first]
  norm_num [pairMap_apply, WithLp.prod_inner_apply, RCLike.inner_apply]

end MathlibExtTest.SpectralIntegralComplex
