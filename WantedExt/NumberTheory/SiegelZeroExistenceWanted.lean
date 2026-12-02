/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelZeroExistenceWanted

/-!
# Siegel zeros [NUM-015]

Source record `NUM-015`.

Clause list (source: `[NUM-015] Siegel Zeros`):
1. Quantifier domain: Dirichlet L-functions attached to a real (quadratic)
   exceptional character (exceptional-character framework), using Mathlib's
   canonical `DirichletCharacter ℂ q` and `χ.LFunction`.
2. Character hypothesis: primitive (`χ.IsPrimitive`), nonprincipal (`χ ≠ 1`),
   real-valued (`(χ n).im = 0` for all `n`), modulus `q` with `[NeZero q]`.
3. L-function hypothesis: Mathlib's `DirichletCharacter.LFunction` (the
   analytic continuation of the Dirichlet series; entire for nonprincipal
   characters), with no bespoke character or continuation records.
4. Zero hypothesis: the zero is real, identified with a real number `β`.
5. Location side condition: near `s = 1`, in the nontrivial range violating
   the Generalized Riemann Hypothesis, formalized as `1 / 2 < β ∧ β < 1`.
6. Vanishing condition: `χ.LFunction β = 0`.
Context only (evidence, not binders): consequences for primes in arithmetic
progressions, Siegel lower bounds, Deuring–Heilbronn repulsion,
and at-most-one-exception principles.
-/

/-- Existence of a Siegel zero: a real zero in `(1 / 2, 1)` of the
`L`-function of some primitive nonprincipal real Dirichlet character,
using Mathlib's canonical `DirichletCharacter ℂ q` and `χ.LFunction`
([NUM-015] Siegel Zeros question: do exceptional real zeros near `s = 1`
violating GRH exist?). -/
def conjecture : Prop :=
  ∃ (q : ℕ), ∃ (_ : NeZero q), ∃ (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧
    χ ≠ 1 ∧
    (∀ n : ℕ, (χ n).im = 0) ∧
    ∃ β : ℝ, (1 / 2 : ℝ) < β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0

/-- Existence of a Landau-Siegel zero of quality at least 2 for a real primitive
Dirichlet character, with `β = 1 - 1 / (η * log D)`.
Source: Stelios Sachpazis, *Primes in arithmetic progressions under the presence
of Landau-Siegel zeroes*, arXiv:2511.16452v2 (19 September 2026), Introduction,
PDF page 2, defining paragraph before Theorem FI; [NUM-015] existence question. -/
def landauSiegelZeroExistence : Prop :=
  ∃ (D : ℕ) (hD : 0 < D) (χ : DirichletCharacter ℂ D) (β η : ℝ),
      χ.IsPrimitive ∧
      (∀ a : ZMod D, (χ a).im = 0) ∧
      2 ≤ η ∧
      β = 1 - 1 / (η * Real.log (D : ℝ)) ∧
      β ≠ 1 ∧
      @DirichletCharacter.LFunction D ⟨hD.ne'⟩ χ (β : ℂ) = 0

/--
Claimed not to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. Every
quantifier case of both targets (all moduli, incl. D = 1, 2 edge cases and Lean division-by-zero
convention). This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target is claimed refuted (unrefereed): Witness would give primitive χ ≠ 1, real β with 1/2 <
β < 1 and χ.LFunction β = 0. Theorem LFunction_ne_zero_of_half_lt_re : ∀ N [NeZero N] (χ :
DirichletCharacter ℂ N) s, 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 applies with Re β >
1/2 and χ ≠ 1: contradiction. Source: A. Sutherland (MIT), 'RH Lean proof: verification files'
(all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; M. Rubinstein,
independent check of the Lean proof of RH and GRH for Dirichlet L-functions (21 Nov 2026),
https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/. Moved from
`OpenConjectures/NumberTheory/SiegelZeroExistence`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

/--
Claimed not to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. Every
quantifier case of both targets (all moduli, incl. D = 1, 2 edge cases and Lean division-by-zero
convention). This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target is claimed refuted (unrefereed): Witness: D > 0, primitive real χ mod D, η ≥ 2, β = 1
- 1/(η·log D), β ≠ 1, χ.LFunction β = 0. Case D = 1: log 1 = 0, so 1/(η·0) = 0 in Lean and β =
1, contradicting β ≠ 1. Case D = 2: (ZMod 2)ˣ is trivial so χ = 1, conductor 1 = 1 ≠ 2
(conductor_one), so χ is not primitive. Case D ≥ 3: η·log D ≥ 2·log 3 > 2.19, so 0 < 1/(η log D)
< 1/2 and β ∈ (1/2, 1); s = β ≠ 1, so LFunction_ne_zero_of_half_lt_re : ∀ N [NeZero N] (χ :
DirichletCharacter ℂ N) s, 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 gives χ.LFunction β
≠ 0 (primitivity not even needed): contradiction. Source: A. Sutherland (MIT), 'RH Lean proof:
verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO
and Mathlib Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/; M. Rubinstein,
independent check of the Lean proof of RH and GRH for Dirichlet L-functions (21 Nov 2026),
https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/. Moved from
`OpenConjectures/NumberTheory/SiegelZeroExistence`.
-/
public theorem_wanted landauSiegelZeroExistence_refuted : ¬ landauSiegelZeroExistence

end MathlibExt.NumberTheory.SiegelZeroExistenceWanted
