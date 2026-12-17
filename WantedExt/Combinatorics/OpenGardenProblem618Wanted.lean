/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Open Garden Problem 618
-/
module

public import Mathlib.Logic.Function.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.OpenGardenProblem618Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `OPG-618`),
CC BY 4.0. -/
/-- Every bijection `π : ℕ → ℕ` is strictly increasing or strictly decreasing on some four-term
arithmetic progression `a, a + d, a + 2 * d, a + 3 * d` with `0 < d`. -/
def conjecture : Prop :=
  ∀ (π : Nat → Nat), Function.Bijective π →
    ∃ (a d : Nat), 0 < d ∧
      ((π a < π (a + d) ∧ π (a + d) < π (a + 2 * d) ∧ π (a + 2 * d) < π (a + 3 * d)) ∨
       (π a > π (a + d) ∧ π (a + d) > π (a + 2 * d) ∧ π (a + 2 * d) > π (a + 3 * d)))

-- Carried source audit `UM-00003040-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): The registered target is reported, unrefereed. Repo target: every bijection pi of
N has a, d>0 with pi monotone on a, a+d, a+2d, a+3d. Passing to rho = pi^{-1}, this says every
permutation rho of N has an increasing-index subsequence forming a 4-term AP with nonzero
difference, exactly the statement Ho refutes (r any nonzero integer, construction on N_0).
Claimed refuted (unrefereed). This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: B. S. Ho, "A 4AP-free permutation of the positive integers",
arXiv:2609.12780 (construction on N_0 directly), https://arxiv.org/abs/2609.12780; Erdos
Problems #196, https://www.erdosproblems.com/196. Moved from
`OpenConjectures/Combinatorics/OpenGardenProblem618`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.OpenGardenProblem618Wanted
