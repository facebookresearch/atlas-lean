/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsRefuted

/-!
# Tests of the refutation of Erdős Problem 363

The proved statement, and the fixed-size refutation it uses, are available under their names.

Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363.
-/

namespace MathlibExtTest.NumberTheory
namespace
  SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsRefuted

open MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted

/-- The statement is proved and available under its name. -/
example : ¬ finitelyManySquareIntervalProducts := finitelyManySquareIntervalProducts_refuted

/-- The fixed-size refutation, which the proof uses, is also available. -/
example : ¬ finitelyManySquareIntervalProductsOfSizes :=
  finitelyManySquareIntervalProductsOfSizes_refuted

end SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsRefuted
end MathlibExtTest.NumberTheory
