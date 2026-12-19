/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveProductDirichletJacobiConvolution

open MetaMathlibExt

example (χ φ : DirichletCharacter ℂ 8) (h : (χ * φ).IsPrimitive) :
    ∑ a : ZMod 8, χ a * φ (2 - a) = 0 := by
  rw [primitive_product_dirichlet_jacobi_convolution χ φ h, MulChar.map_nonunit _
    (show ¬IsUnit (2 : ZMod 8) by decide), zero_mul]
