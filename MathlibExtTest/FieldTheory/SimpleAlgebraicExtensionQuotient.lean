/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.SimpleAlgebraicExtensionQuotient

/-!
# Tests for simple algebraic extensions as quotients

For an element of a finite extension, the three parts of the statement apply.
-/

namespace MathlibExtTest.FieldTheory.SimpleAlgebraicExtensionQuotient

open MetaMathlibExt _root_.Polynomial IntermediateField

example (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (α : E) :
    RingHom.ker (aeval α : F[X] →ₐ[F] E) = Ideal.span {minpoly F α} :=
  (ker_aeval_and_adjoinRoot_equiv_and_adjoin_eq F E α (Algebra.IsAlgebraic.isAlgebraic α)).1

example (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (α : E) :
    F⟮α⟯.toSubalgebra = Algebra.adjoin F {α} :=
  (ker_aeval_and_adjoinRoot_equiv_and_adjoin_eq F E α (Algebra.IsAlgebraic.isAlgebraic α)).2.2

end MathlibExtTest.FieldTheory.SimpleAlgebraicExtensionQuotient
