/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinearProgramming

/-!
# Data for linear-program encoding sizes

The result record keeps both size measures and their components alongside the corresponding
real inequality-form linear program. `LinearProgram.encodingSizes` computes the fields from
integer equality-form data.
-/

public section

namespace MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram

/-- **Linear-program encoding size data.** A record of a real linear program with `n` variables
and `m + m` inequality constraints, together with a place to store the size measures of its
integer equality-form input. The record itself does not impose any equations on the fields. -/
structure EncodingSizes (m n : ℕ) where
  /-- The real inequality-form program associated with the input. -/
  program : LinearProgram n (m + m)
  /-- The sum of the signed entry sizes of the constraint matrix. -/
  sizeA : ℕ
  /-- The sum of the signed entry sizes of the right-hand side. -/
  sizeB : ℕ
  /-- The sum of the signed entry sizes of the objective vector. -/
  sizeC : ℕ
  /-- The largest absolute determinant of a square submatrix. -/
  detMax : ℕ
  /-- The largest magnitude of a right-hand-side entry. -/
  bMax : ℕ
  /-- The largest magnitude of an objective coefficient. -/
  cMax : ℕ
  /-- The total signed entry size of the input. -/
  inputSize : ℕ
  /-- The size measure based on the three maxima and the dimensions. -/
  L : ℕ

end MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram
