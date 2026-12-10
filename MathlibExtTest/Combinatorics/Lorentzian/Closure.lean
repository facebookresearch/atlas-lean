/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Lorentzian.Closure
import MathlibExt.Combinatorics.BivariateLorentzian
import Mathlib.Tactic.NormNum

open Finsupp MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

-- With at least one variable, the Lorentzian polynomials form a closed set.
example (n d : ℕ) (hn : 0 < n) : IsClosed (L n d) :=
  theorem_2_25 n d hn ▸ isClosed_closure

-- Strictly Lorentzian polynomials are Lorentzian.
example (n d : ℕ) (hn : 0 < n) : Ŀ n d ⊆ L n d :=
  theorem_2_25 n d hn ▸ subset_closure

-- The inclusion of the closure in `L n d` needs no variables, unlike the equality.
example (d : ℕ) : closure (Ŀ 0 d) ⊆ L 0 d :=
  MathlibExt.Combinatorics.Lorentzian.closure_strict_subset_L d

-- `x³ + y³` (Brändén and Huh, Example 2.4) has Lorentzian partial derivatives but is not a limit
-- of strictly Lorentzian polynomials: its positive endpoint coefficients enclose a zero.
private noncomputable def cubic : H 2 3 :=
  ⟨X 0 ^ 3 + X 1 ^ 3, (isHomogeneous_X_pow 0 3).add (isHomogeneous_X_pow 1 3)⟩

example : cubic ∉ closure (Ŀ 2 3) := by
  rw [theorem_2_25 2 3 (by decide)]
  intro h
  have hg := ((bivariate_mem_L_iff cubic).1 h).2.2 0 1 3 (by decide) (by decide) (by decide)
  norm_num [cubic, coeff_X_pow, Finsupp.ext_iff, Fin.forall_fin_two] at hg
