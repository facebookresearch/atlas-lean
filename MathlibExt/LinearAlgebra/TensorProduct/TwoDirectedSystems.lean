/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.LinearAlgebra.TensorProduct.DirectedSystem

/-!
# Tensoring two directed module systems

For directed systems of modules over a commutative semiring, the diagonal tensor limit is
linearly equivalent to the tensor product of the two limits. Its canonical comparison is
`TensorProduct.directLimitDiagonal`.
-/
