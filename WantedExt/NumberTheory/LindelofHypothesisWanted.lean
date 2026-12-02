/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lindelöf hypothesis
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter Asymptotics

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

noncomputable section

/-!
This module also formalizes Optimization Problem 62a from
`teorth/optimizationproblems` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

/-- The point `1/2 + it` on the critical line. -/
def criticalLinePoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- The Lindelöf hypothesis: on the critical line, `ζ(1/2 + it)` grows more
slowly than any positive power of `t` as `t → +∞`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖) =o[atTop]
      (fun t : ℝ ↦ Real.rpow t ε)

/-- A nonnegative exponent `θ` is admitted when every positive `ε` has one
positive constant, chosen before `t`, giving the global pointwise bound. -/
def IsAdmissibleExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ,
          ‖riemannZeta (criticalLinePoint t)‖ ≤
            C * Real.rpow (1 + |t|) (θ + ε)

/-- The infimal nonnegative pointwise-growth exponent `μ_ζ`. -/
noncomputable def lindelofPointwiseGrowthExponent : ENNReal :=
  sInf {x : ENNReal |
    ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ}

/-- Optimization Problems constant `C₆₂ₐ = μ_ζ`. -/
noncomputable abbrev C62a : ENNReal :=
  lindelofPointwiseGrowthExponent

/-- The source's equivalence between the Lindelöf hypothesis and `C₆₂ₐ = 0`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def conjecture_iff_C62a_eq_zero : Prop :=
  conjecture ↔ C62a = 0

/-- The unconditional convexity upper bound `C₆₂ₐ ≤ 1/4`. -/
def convexityUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 4 : ℝ)

/-- The Hardy–Littlewood upper bound `C₆₂ₐ ≤ 1/6`. -/
def hardyLittlewoodUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 6 : ℝ)

/-- Bourgain's upper bound `C₆₂ₐ ≤ 13/84`. -/
def bourgainUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (13 / 84 : ℝ)

/-- The trivial lower bound `0 ≤ C₆₂ₐ`. -/
def zeroLowerBound : Prop :=
  0 ≤ C62a

end

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): RH (verified) + Littlewood 1924 / Chandee-Soundararajan Thm 1.1:
|ζ(1/2+it)| ≪ exp(((log 2)/2 + o(1)) log t / log log t) = t^{o(1)}, so it is o(t^ε) for every ε
> 0. Source: V. Chandee, K. Soundararajan, 'Bounding |ζ(1/2+it)| on the Riemann hypothesis',
Bull. LMS 43 (2011); arXiv:0908.2008, Theorem 1.1 (assume RH); intro: 'In 1924 Littlewood proved
that RH implies a strong form of the Lindelöf hypothesis', https://arxiv.org/abs/0908.2008; A.
Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished, page updated
2026-11-25); five verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib Initiative, 'Lean verification of the
Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted conjecture_holds : conjecture

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): The verified RH and the cited Littlewood bound give the registered
growth exponent C62a = 0, including the compact remainder and negative ordinates. For the exact
target conjecture_iff_C62a_eq_zero: Both sides hold. Source: V. Chandee, K. Soundararajan,
'Bounding |ζ(1/2+it)| on the Riemann hypothesis', Bull. LMS 43 (2011); arXiv:0908.2008, Theorem
1.1 (assume RH); intro: 'In 1924 Littlewood proved that RH implies a strong form of the Lindelöf
hypothesis', https://arxiv.org/abs/0908.2008; A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted conjecture_iff_C62a_eq_zero_holds : conjecture_iff_C62a_eq_zero

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): The verified RH and the cited Littlewood bound give the registered
growth exponent C62a = 0, including the compact remainder and negative ordinates. For the exact
target convexityUpperBound: C62a = 0 ≤ 1/4 (also unconditional). Source: V. Chandee, K.
Soundararajan, 'Bounding |ζ(1/2+it)| on the Riemann hypothesis', Bull. LMS 43 (2011);
arXiv:0908.2008, Theorem 1.1 (assume RH); intro: 'In 1924 Littlewood proved that RH implies a
strong form of the Lindelöf hypothesis', https://arxiv.org/abs/0908.2008; A. Sutherland (MIT),
'RH Lean proof: verification files' (all checks finished, page updated 2026-11-25); five
verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib Initiative, 'Lean verification of the
Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted convexityUpperBound_holds : convexityUpperBound

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): The verified RH and the cited Littlewood bound give the registered
growth exponent C62a = 0, including the compact remainder and negative ordinates. For the exact
target hardyLittlewoodUpperBound: 0 ≤ 1/6. Source: V. Chandee, K. Soundararajan, 'Bounding
|ζ(1/2+it)| on the Riemann hypothesis', Bull. LMS 43 (2011); arXiv:0908.2008, Theorem 1.1
(assume RH); intro: 'In 1924 Littlewood proved that RH implies a strong form of the Lindelöf
hypothesis', https://arxiv.org/abs/0908.2008; A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted hardyLittlewoodUpperBound_holds : hardyLittlewoodUpperBound

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): The verified RH and the cited Littlewood bound give the registered
growth exponent C62a = 0, including the compact remainder and negative ordinates. For the exact
target bourgainUpperBound: 0 ≤ 13/84. Source: V. Chandee, K. Soundararajan, 'Bounding
|ζ(1/2+it)| on the Riemann hypothesis', Bull. LMS 43 (2011); arXiv:0908.2008, Theorem 1.1
(assume RH); intro: 'In 1924 Littlewood proved that RH implies a strong form of the Lindelöf
hypothesis', https://arxiv.org/abs/0908.2008; A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted bourgainUpperBound_holds : bourgainUpperBound

/--
Claimed to hold (unrefereed): The registered proposition targets follow from the reported, unrefereed RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 6
proposition targets and 2 data targets, including the historical Optimization Problems bound
rows. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): The verified RH and the cited Littlewood bound give the registered
growth exponent C62a = 0, including the compact remainder and negative ordinates. For the exact
target zeroLowerBound: ENNReal is nonnegative. Source: V. Chandee, K. Soundararajan, 'Bounding
|ζ(1/2+it)| on the Riemann hypothesis', Bull. LMS 43 (2011); arXiv:0908.2008, Theorem 1.1
(assume RH); intro: 'In 1924 Littlewood proved that RH implies a strong form of the Lindelöf
hypothesis', https://arxiv.org/abs/0908.2008; A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Lean FRO and Mathlib
Initiative, 'Lean verification of the Riemann Hypothesis' (21 Nov 2026),
https://leanprover-community.github.io/blog/posts/riemann-hypothesis/. Moved from
`OpenConjectures/NumberTheory/LindelofHypothesis`.
-/
public theorem_wanted zeroLowerBound_holds : zeroLowerBound

end MathlibExt.NumberTheory.LindelofHypothesisWanted
