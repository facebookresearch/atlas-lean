/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-030-0069`), CC BY 4.0.
# Vinogradov's least quadratic non-residue conjecture

J. Cooper, *Combinatorial Problems I Like*.

The source asks whether the least quadratic *residue* modulo `p` is at most `p^ε`; read literally
this is trivial (`1` is always a residue), and the intended question is Vinogradov's conjecture on
the least quadratic *non-residue*. "At most `p^ε` for every `ε > 0`" is formalized with a constant:
for every `ε > 0` there is `C` such that every odd prime `p` has a non-residue `n` with
`1 ≤ n ≤ C p^ε`.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.AMR30Problem69Wanted

/-- Vinogradov's conjecture: for every `ε > 0` there is `C` such that every odd prime `p` has a
quadratic non-residue `n` with `0 < n ≤ C p^ε`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * (p : ℝ) ^ ε ∧ ¬ IsSquare (n : ZMod p)

-- Carried source audit `AMR-030-0069` (see the Moved/ record).

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All odd
primes; hypothesis of the cited theorem is GRH for Dirichlet L-functions only, inside the
verified scope. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: E. Carneiro, M. Milinovich, E. Quesada-Herrera, A. P. Ramos,
'Fourier optimization, the least quadratic non-residue, and the least prime in an arithmetic
progression', arXiv:2404.08380, Theorem 1; hypothesis stated as 'the Generalized Riemann
Hypothesis (GRH) for Dirichlet L-functions', https://arxiv.org/abs/2404.08380; Exposition
arXiv:2411.05095, Theorem 2 (n_p < (61/80) log² p under GRH, p large) and §5 recalling Ankeny
1952, https://arxiv.org/abs/2411.05095; K. McGown, E. Treviño, 'The least quadratic non-residue'
(survey): Ankeny under GRH, Bach n_p ≤ 2 log² p,
https://campus.lakeforest.edu/trevino/SurveyLeastNonResidue.pdf; A. Sutherland (MIT), 'RH Lean
proof: verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/. Moved
from `OpenConjectures/NumberTheory/AMR30Problem69`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.AMR30Problem69Wanted
