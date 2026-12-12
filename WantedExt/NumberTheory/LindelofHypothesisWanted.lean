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

/-- The constant `C₆₂ₐ = μ_ζ` of the catalogue Optimization Constants in Mathematics. -/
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
**The Lindelöf hypothesis, as a statement.** The statement that for every `ε > 0`,
`‖riemannZeta (1 / 2 + Complex.I * t)‖ = o(t ^ ε)` as `t → +∞`, with `Real.rpow t ε` (the Lindelöf
hypothesis `conjecture`).

The Lindelöf hypothesis, that $\zeta(1/2+it) = O(t^{\varepsilon})$ as $t \to \infty$ for every
$\varepsilon > 0$, is posed in E. Lindelöf, Quelques remarques sur la croissance de la fonction
$\zeta(s)$, Bull. Sci. Math. 32 (1908), 341–356.

As of 7 December 2026, this statement is not proved here, and it is solved in the following form
only: for every `ε > 0` there are `C` and `t₀` with `‖ζ(σ + it)‖ ≤ C |t| ^ ε` for all
`1 / 2 ≤ σ ≤ 1` and `|t| ≥ t₀`. That form follows from Mathlib's `RiemannHypothesis`, which has a
Lean proof outside this library (the theorem `riemannHypothesis` of Levent Alpöge's Lean library of
20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here), by Lemma 8 of
Venkatasubbareddy and Sankaranarayanan (2024), proved in this library under that hypothesis as
`MetaMathlibExt.zeta_le_rpow_of_riemannHypothesis` (Lean 4, Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`,
`Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

**The source's claims beyond the statement above.** Harper (2020, §2; quoted from the seminar text,
Séminaire Bourbaki no 1159 (March 2019), p. 8) writes: "the classical Lindelöf Hypothesis (the truth
of which follows from the Riemann Hypothesis) conjectures that …" (formula elided), where the
bound is $|\zeta(1/2+it)| \ll_\varepsilon t^\varepsilon$ for every $\varepsilon > 0$ and all
large $t$.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Lean FRO and Mathlib Initiative, Lean
verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on
23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md;
L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as
mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at
commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH
Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November
2026), Source archive row; Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24 (2024), Article A110,
Lemma 8; E. Lindelöf, Quelques remarques sur la croissance de la fonction ζ(s), Bull. Sci. Math. 32
(1908), 341–356. -/
public theorem_wanted conjecture_holds : conjecture

/--
The statement that the Lindelöf hypothesis `conjecture` holds if and only if `C62a = 0`
(`conjecture_iff_C62a_eq_zero`). Here `C62a` is the infimum, in `ENNReal`, of the exponents
`θ ≥ 0` such that for every `ε > 0` some `C > 0` gives
`‖riemannZeta (criticalLinePoint t)‖ ≤ C * (1 + |t|) ^ (θ + ε)` for every real `t`.

The catalogue Optimization Constants in Mathematics states, for its constant C₆₂ₐ: "The Lindelof
hypothesis is the conjecture that |ζ(1/2+it)| ≪ t^ε for every ε>0, which is equivalent to C62a=0."

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₆₂ₐ, `constants/62a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, description.
-/
public theorem_wanted conjecture_iff_C62a_eq_zero_holds : conjecture_iff_C62a_eq_zero

/--
The statement that `C62a ≤ ENNReal.ofReal (1 / 4)` (`convexityUpperBound`).

Harper (2020, §2; quoted from the seminar text, p. 8) writes that general complex analysis
arguments ("convexity") "can prove a bound" with exponent `1/4 + ε`; the catalogue Optimization
Constants in Mathematics lists `1/4` as the convexity bound for its constant C₆₂ₐ.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems), constant C₆₂ₐ, `constants/62a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known
upper bounds.
-/
public theorem_wanted convexityUpperBound_holds : convexityUpperBound

/--
The statement that `C62a ≤ ENNReal.ofReal (1 / 6)` (`hardyLittlewoodUpperBound`).

Harper (2020, §2; quoted from the seminar text, p. 8) writes that "long ago Hardy and Littlewood
proved the bound" with exponent `1/6 + ε`; the catalogue Optimization Constants in Mathematics lists
`1/6` as the Hardy–Littlewood bound for its constant C₆₂ₐ.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems), constant C₆₂ₐ, `constants/62a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known
upper bounds.
-/
public theorem_wanted hardyLittlewoodUpperBound_holds : hardyLittlewoodUpperBound

/--
The statement that `C62a ≤ ENNReal.ofReal (13 / 84)` (`bourgainUpperBound`).

Bourgain (2017, abstract) writes: "In particular, this leads to an improved bound
|ζ(1/2 + it)| ≪ t^(13/84+ε) for the zeta function on the critical line".

Source: J. Bourgain, Decoupling, exponential sums and the Riemann zeta function, J. Amer. Math.
Soc. 30 (2017), no. 1, 205–224, https://doi.org/10.1090/jams/860.
-/
public theorem_wanted bourgainUpperBound_holds : bourgainUpperBound

/--
The statement that `0 ≤ C62a` (`zeroLowerBound`).

The catalogue Optimization Constants in Mathematics lists the lower bound `0` for its constant C₆₂ₐ
as "Trivial from the definition".

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₆₂ₐ, `constants/62a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds.
-/
public theorem_wanted zeroLowerBound_holds : zeroLowerBound

end MathlibExt.NumberTheory.LindelofHypothesisWanted
