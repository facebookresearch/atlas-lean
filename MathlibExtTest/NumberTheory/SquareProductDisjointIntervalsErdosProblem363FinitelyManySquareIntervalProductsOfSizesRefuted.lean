/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsOfSizesRefuted

/-!
# Tests of the fixed-size square-product refutation

A concrete collection has eight disjoint positive blocks of size four and a square product.
The refutation also rules out the assertion of finiteness for every fixed number of blocks.

Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363.
-/

namespace MathlibExtTest.NumberTheory
namespace
  SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsOfSizesRefuted

open MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted

example : IsSquareIntervalCollection [4, 4, 4, 4, 4, 4, 4, 4]
    [Finset.Icc 80632 80635,
      Finset.Icc 40312 40315,
      Finset.Icc 26872 26875,
      Finset.Icc 20152 20155,
      Finset.Icc 16124 16127,
      Finset.Icc 13436 13439,
      Finset.Icc 11516 11519,
      Finset.Icc 10076 10079] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I hI
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨_, _, ?_, rfl⟩
      decide
  · decide
  · decide
  · exact ⟨1960499922095621458834213871300111503804047792062936379965116262400000, by decide⟩

example : ¬ finitelyManySquareIntervalProducts := by
  intro h
  apply finitelyManySquareIntervalProductsOfSizes_refuted
  intro ks hks
  apply (h ks.length).subset
  intro S hS
  have hc := congrArg List.length hS.2.2.1
  refine ⟨by simpa using hc, ?_, hS.1, hS.2.1, rfl, hS.2.2.2⟩
  intro I hI
  apply hks I.card
  rw [← hS.2.2.1]
  exact List.mem_map.mpr ⟨I, hI, rfl⟩

end SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsOfSizesRefuted
end MathlibExtTest.NumberTheory
