/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryParentPairIdentification
import Mathlib.Tactic

/-! # Identifying two unlabelled binary codewords

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Vadhan defines coordinate disagreement and asks about linear-code minimum weight. The equivalence of intersecting supports with the absence of a third coordinatewise descendant is Proposition 3(1) of H. G. Schaathun and T. Helleseth, *Separating and Intersecting Properties of BCH and Kasami Codes* (2003), §3 (not read; unverified), in its (2,1)-separating form. The unordered-parent identification model is set up here. -/

open MathlibExt.InformationTheory.BinaryParentPairIdentification
namespace BinaryParentPairIdentificationTest
private abbrev W := Fin 2 → ZMod 2
-- The complete two-bit code confuses 00/11 with 01/10. Both unordered symbol sets are
-- {0,1} at each site, but the parent pairs are different even up to interchange.
private def a : W := ![0,0]
private def b : W := ![1,1]
private def u : W := ![0,1]
private def v : W := ![1,0]
example : Same a b u v ∧ u ≠ a ∧ u ≠ b := by
  constructor
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
example : ¬ Intersecting (⊤ : Submodule (ZMod 2) W) := by
  intro h; have d : Desc a b u := by intro i; fin_cases i <;> decide +kernel
  have e := (descendants _).mp h a (by simp) b (by simp) u (by simp) d
  have impossible : ¬(u=a ∨ u=b) := by decide +kernel
  exact impossible e
end BinaryParentPairIdentificationTest
