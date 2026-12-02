/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Completeness of the idoneal numbers
-/
module

public import Mathlib.Data.Finset.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.IdonealNumbersCompletenessWanted

/-- An idoneal (Euler convenient) number, in the equivalent
`ab + bc + ca` characterization. -/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧
    ¬ ∃ a b c : ℕ,
      0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

/-- The 65 known idoneal numbers. -/
def knownIdonealNumbers : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
   30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105,
   112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312,
   330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848}

/-- Euler's idoneal-number completeness conjecture. -/
def conjecture : Prop :=
  ∀ n : ℕ, IsIdoneal n → n ∈ knownIdonealNumbers

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All n >
0; equivalence of the ab+bc+ca form with Euler's definition proven by explicit bijection to Kani
Prop. 17(a). This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: E. Kani, 'Idoneal numbers and some generalizations', Ann. Sci. Math.
Québec 35 (2011) 197-227: Prop. 17(a), Remark 18(a), Theorem 1, Theorem 22 (Weinberger),
Corollary 23, Remark 24(b), https://www.labmath.uqam.ca/~annales/volumes/35-2/PDF/197-227.pdf;
A. Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished, page updated
2026-11-25); five verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/. Moved from
`OpenConjectures/NumberTheory/IdonealNumbersCompleteness`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.IdonealNumbersCompletenessWanted
