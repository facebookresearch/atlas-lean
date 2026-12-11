/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiscriminantMinusThreeExplicitReductionChain

open MetaMathlibExt BinaryQuadraticForm

example : ProperlyEquivalent (3, 9, 7) (1, 1, 1) :=
  discriminant_minus_three_explicit_reduction_chain.2.2.2.2.2
