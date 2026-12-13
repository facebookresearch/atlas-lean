/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuarticBinomialProfiles

open Polynomial

#print axioms quartic_binomial_factor_degrees

-- In characteristic three, a nonsquare gives two irreducible quadratics.
example : ∃ L : List (ZMod 3)[X], L.prod = X^4-C 2 ∧
    (∀ g ∈ L, g.Monic ∧ Irreducible g) ∧ L.map natDegree = [2,2] := by
  have h := (quartic_binomial_factor_degrees (p := 3) (by decide) 2 (by decide)).2
  have hn : ¬IsSquare (2 : ZMod 3) := by
    rintro ⟨r,hr⟩; exact (by decide +kernel : ∀ r : ZMod 3, 2 ≠ r*r) r hr
  simpa [hn] using h
