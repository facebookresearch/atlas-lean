/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
public import MathlibExt.Algebra.Homology.ChainGradedPairingHomology

/-!
# Descent data for chain-pairing homology maps

The chain-map law of a pairing gives the cycle and boundary conditions needed
to descend its cycle pairing to homology.
-/

@[expose] public noncomputable section

universe v u
open CategoryTheory Limits MonoidalCategory
namespace HomologicalComplex.ChainGradedPairing
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  {K₁ K₂ K₃ : ChainComplex C ℕ} [K₁.HasTensor K₂]

/-- The chain-map law supplies the cycle and boundary descent conditions. -/
noncomputable def homologyDescentData (P : ChainGradedPairing K₁ K₂ K₃) :
    HomologyDescentData P where
  cycles_d := cycles_d_of_chainMap P
  left_factor := left_factor_of_chainMap P
  right_factor := right_factor_of_chainMap P

end HomologicalComplex.ChainGradedPairing
