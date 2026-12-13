/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeQuartetsOfMonicDegreeTenPolynomialsOverTwo

import Mathlib

open MetaMathlibExt

example (p : Polynomial (ZMod 2)) (hm : p.Monic) (hd : p.natDegree = 10) :
    ∃ a b : Polynomial (ZMod 2), a ^ 2 + Polynomial.X * b ^ 2 = p := by
  obtain ⟨t, h, _⟩ :=
    (squarefree_quartets_of_monic_degree_ten_polynomials_over_two.1 p).mp ⟨hm, hd⟩
  exact ⟨_, _, h⟩
