/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.SeparableBaseChange

/-!
# Tests for irreducibility under finite separable base change
-/

@[expose] public section

namespace MathlibExtTest.FieldTheory.SeparableBaseChange

open TensorProduct

/-- The spectrum of `K ⊗[k] k'` is irreducible for `k` algebraically closed in `K` and `k'/k`
finite separable. -/
example {k K k' : Type} [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k']
    [IsIntegrallyClosedIn k K] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[k] k')) :=
  PrimeSpectrum.irreducibleSpace_tensorProduct_of_isSeparable k K k'

end MathlibExtTest.FieldTheory.SeparableBaseChange
