/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicAlphabetShellEnumerator
import Mathlib.Tactic

/-! # Distance shells over cyclic alphabets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133; §5.1.2, Definition 5.6, p. 135. Vadhan counts Hamming balls for aligned substitutions. The distance here charges circular symbol displacements, so the even antipode must not be counted twice. -/

open MathlibExt.InformationTheory.CyclicAlphabetShellEnumerator
namespace CyclicAlphabetShellEnumeratorTest
-- Over four residues the one antipode has weight two. In two positions total weight
-- two has two single-antipode choices and four ways of using a unit step twice.
example : ways 4 2=1 ∧ shell 4 2 2=6 := by decide +kernel
end CyclicAlphabetShellEnumeratorTest
