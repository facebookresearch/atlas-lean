/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompositionNormQuadraticTraceIdentity

open MetaMathlibExt

example {F A : Type*} [Field F] [NeZero (2 : F)] [NonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] (N : QuadraticForm F A)
    (nd : N.polarBilin.Nondegenerate) (hm : ∀ x y, N (x * y) = N x * N y)
    (x : A) (traceZero : N.polarBilin x 1 = 0) : x * x + N x • (1 : A) = 0 := by
  simpa [traceZero] using composition_norm_quadratic_trace_identity F A N nd hm x
