/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic

@[expose] public section

namespace MathlibExt.Complexity
open LinearMap Matrix Module TensorProduct
open scoped Kronecker TensorProduct

/-- **Ranks multiply for the product of two communication tables.**
Let two finite rectangular tables have entries in one field. Index the new rows by pairs
of rows and the new columns by pairs of columns, multiplying the corresponding entries.
The column rank of this combined table is the product of the original column ranks.
Empty row or column sets are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22,
Fact 2.6, p. 34, for ranks of a Kronecker product in the discussion of real
communication matrices. The version for finite rectangular tables over an arbitrary
field, including empty index sets, is proved here. -/
theorem tensor_communication_rank {K I J U V : Type*} [Field K]
    [Finite I] [Fintype J] [Finite U] [Fintype V]
    (A : Matrix I J K) (B : Matrix U V K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let _ := Fintype.ofFinite I; let _ := Fintype.ofFinite U
  let i := Pi.basisFun K I; let j := Pi.basisFun K J
  let u := Pi.basisFun K U; let v := Pi.basisFun K V
  let f := Matrix.toLin j i A; let g := Matrix.toLin v u B
  rw [rank_eq_finrank_range_toLin _ (i.tensorProduct u) (j.tensorProduct v),
    Matrix.toLin_kronecker,rank_eq_finrank_range_toLin A i j,rank_eq_finrank_range_toLin B u v]
  change finrank K (range (TensorProduct.map f g)) = finrank K (range f) * finrank K (range g)
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj
      (Flat.tensorProduct_mapIncl_injective_of_right (range f) (range g)),
    Module.finrank_tensorProduct]

end MathlibExt.Complexity
