/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.QuasigroupTerms

/-! # Tests for `MathlibExt.Algebra.QuasigroupTerms` -/

namespace MathlibExtTest.Algebra.QuasigroupTerms

open MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted

/-- A variable evaluates to its assigned value. -/
example (o : QOps ℕ) (x : ℕ → ℕ) (i : ℕ) : (QTerm.var i).eval o x = x i := rfl

/-- A product of terms evaluates through the multiplication of the algebra. -/
example (o : QOps ℕ) (x : ℕ → ℕ) :
    (QTerm.mul (.var 0) (.var 1)).eval o x = o.1 (x 0) (x 1) := rfl

/-- A left quotient evaluates through the left division of the algebra. -/
example (o : QOps ℕ) (x : ℕ → ℕ) :
    (QTerm.ldiv (.var 0) (.var 1)).eval o x = o.2.1 (x 0) (x 1) := rfl

end MathlibExtTest.Algebra.QuasigroupTerms
