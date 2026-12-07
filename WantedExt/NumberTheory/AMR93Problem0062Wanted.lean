/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-093-0062`), CC BY 4.0.
# The value of the de Bruijn–Newman constant

Wikipedia, *List of unsolved problems in mathematics* (revision 1366636767), Number theory.
-/
module

public import MathlibExt.NumberTheory.DeBruijnNewman
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.AMR93Problem0062Wanted

open MathlibExt.NumberTheory.DeBruijnNewman

/-- The conjectured value (Newman's conjecture together with the Riemann hypothesis): `Λ = 0`, for
the de Bruijn–Newman constant `Λ = inf {t | all zeros of H_t are real}` of MathlibExt
(`H_t(z) = ∫_0^∞ e^{t u²} Φ(u) cos(z u) du` with Newman's kernel `Φ`).
Rodgers and Tao proved `Λ ≥ 0`, and `Λ ≤ 0` is equivalent to the Riemann hypothesis. -/
def conjecture : Prop :=
  deBruijnNewmanConstant = 0

-- Carried source audit `AMR-093-0062` (see the Moved/ record).

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. Single
target; full MathlibExt definitions compared term by term against the published definitions.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: B. Rodgers, T. Tao, 'The De Bruijn-Newman constant is non-negative', Forum
Math. Pi 8 (2020) e6; arXiv:1801.05914: eqs. (1)-(4), Newman threshold property, 'The Riemann
hypothesis is then clearly equivalent to the upper bound Λ ≤ 0', Theorem 1 (Λ ≥ 0),
https://arxiv.org/abs/1801.05914; A. Sutherland (MIT), 'RH Lean proof: verification files' (all
checks finished, page updated 2026-11-25); five verified theorem statements quoted verbatim,
over Mathlib definitions, https://math.mit.edu/~drew/grh/. Moved from
`OpenConjectures/NumberTheory/AMR93Problem0062`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.AMR93Problem0062Wanted
