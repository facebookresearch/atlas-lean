/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Analysis.CStarAlgebra.Weight.GNSLeftOperatorScalingSmoke
public import MathlibExt.Analysis.CStarAlgebra.Weight.TomitaCoreAlgebra

/-!
# Tomita core operations for the faithful matrix trace

The trace weight and its faithfulness proof are constructed in the importing
GNS test. The products below distinguish i E₀₁ E₁₀ = i E₀₀, while the
involution sends i E₀₁ to -i E₁₀. The core keeps its original subspace norm.
-/

@[expose] public section
noncomputable section

open CStarAlgebra.ScalarWeight MathlibExtTest.WeightMatrixTrace
open scoped ComplexOrder NNReal ENNReal Matrix

namespace MathlibExtTest.WeightTomitaCore

local instance coreRing : NonUnitalRing traceWeight.tomitaCore :=
  traceWeight.tomitaCoreNonUnitalRing traceWeight_faithful

local instance coreStar : Star traceWeight.tomitaCore :=
  traceWeight.tomitaCoreStar traceWeight_faithful

local instance coreStarRing : StarRing traceWeight.tomitaCore :=
  traceWeight.tomitaCoreStarRing traceWeight_faithful

private def x : traceWeight.finiteStarSquareSubalgebra :=
  finiteMatrix (CStarMatrix.ofMatrix !![0, Complex.I; 0, 0])

private def y : traceWeight.finiteStarSquareSubalgebra :=
  finiteMatrix (CStarMatrix.ofMatrix !![0, 0; 1, 0])

private def xy : traceWeight.finiteStarSquareSubalgebra :=
  finiteMatrix (CStarMatrix.ofMatrix !![Complex.I, 0; 0, 0])

private def xStar : traceWeight.finiteStarSquareSubalgebra :=
  finiteMatrix (CStarMatrix.ofMatrix !![0, 0; -Complex.I, 0])

private theorem product_value : x * y = xy := by
  apply Subtype.ext
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, y, xy, finiteMatrix, CStarMatrix.mul_apply, Fin.sum_univ_two]

private theorem star_value : star x = xStar := by
  apply Subtype.ext
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, xStar, finiteMatrix, CStarMatrix.star_apply, Complex.star_def]

-- The public product law yields the actual matrix product, in its original GNS image.
example : traceWeight.tomitaCoreProduct traceWeight_faithful
    (traceWeight.tomitaCoreEquiv traceWeight_faithful x)
    (traceWeight.tomitaCoreEquiv traceWeight_faithful y) =
    traceWeight.tomitaCoreEquiv traceWeight_faithful xy := by
  rw [traceWeight.tomitaCoreProduct_original]
  exact congrArg (traceWeight.tomitaCoreEquiv traceWeight_faithful) product_value

-- The inverse star homomorphism recovers the nonreal adjoint matrix.
example : traceWeight.fromTomitaCoreStarAlgHom traceWeight_faithful
    (star (traceWeight.toTomitaCoreStarAlgHom traceWeight_faithful x)) = xStar := by
  rw [map_star]
  change star ((traceWeight.tomitaCoreEquiv traceWeight_faithful).symm
    (traceWeight.tomitaCoreEquiv traceWeight_faithful x)) = xStar
  rw [LinearEquiv.symm_apply_apply]
  exact star_value

-- Both public star homomorphisms roundtrip the nonzero off-diagonal element.
example : traceWeight.fromTomitaCoreStarAlgHom traceWeight_faithful
    (traceWeight.toTomitaCoreStarAlgHom traceWeight_faithful x) = x := by
  change (traceWeight.tomitaCoreEquiv traceWeight_faithful).symm
    (traceWeight.tomitaCoreEquiv traceWeight_faithful x) = x
  exact LinearEquiv.symm_apply_apply _ _

end MathlibExtTest.WeightTomitaCore
end
