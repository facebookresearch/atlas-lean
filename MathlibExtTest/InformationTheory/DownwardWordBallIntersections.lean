/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DownwardWordBallIntersections
import Mathlib.Tactic

/-! # Intersections of downward binary error balls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses open ordinary Hamming balls for symmetric substitution errors. H. Zhou, A. Jiang and J. Bruck, *Nonuniform Codes for Correcting Asymmetric Errors in Data Storage*, §II, definition of the one-sided ball $S_s(x)$, and Lemma 2 (disjoint balls with codeword-dependent budgets). The exact counts and the unequal-budget overlap test are derived here. -/

open MathlibExt.InformationTheory.DownwardWordBallIntersections Finset
namespace DownwardWordBallIntersectionsTest
-- Only 0 and 1 are common ones. The first parent can lose two bits, the second one;
-- retaining at least one common bit gives precisely three compatible received supports.
private def a : Finset (Fin 4) := {0,1,2}
private def b : Finset (Fin 4) := {0,1}
example : #(ball a 2 ∩ ball b 1) = 3 ∧ #(ball a 0 ∩ ball b 2) = 0 := by decide +kernel
-- The second parent can itself be observed from the first with budget one, despite the
-- second parent having no errors at all.
example : b ∈ ball a 1 ∩ ball b 0 := by decide +kernel
end DownwardWordBallIntersectionsTest
