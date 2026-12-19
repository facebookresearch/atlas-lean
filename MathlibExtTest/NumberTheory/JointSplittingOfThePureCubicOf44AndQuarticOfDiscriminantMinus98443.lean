/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JointSplittingOfThePureCubicOf44AndQuarticOfDiscriminantMinus98443

open MetaMathlibExt Polynomial

example :
    let c : ℚ[X] := X ^ 3 + 44
    let q : ℚ[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7
    Module.finrank ℚ (c * q).SplittingField = 144 :=
  disjoint_splitting_fields_for_the_pure_cubic_and_quartic.2.2.2.2.2.2.1

example :
    ((Finset.range 1001).filter (fun p ↦ p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11 ∧ p ≠ 98443)).card =
      165 :=
  joint_prime_factorizations_of_the_pure_cubic_and_quartic.1
