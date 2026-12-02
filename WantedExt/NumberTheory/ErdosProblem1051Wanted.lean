/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1051
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

/-! Source record `FC-ErdosProblem1051`, ported from FormalConjectures
`ErdosProblems/1051.lean` (`def GrowthCondition`, `noncomputable def
ErdosSeries`, `theorem erdos_1051`, `rapid_growth`) and checked against
erdosproblems.com/1051. Status: claimed to hold (unrefereed) (Aletheia [Fe26];
Barreto–Kang–Kim–Kovač–Zhang [BKKKZ26]; formalized in Lean). The two
conjoined claims are split into the established targets
`mainIrrationality` and `rapidGrowthCase`. -/

/-- An integer sequence satisfies the growth condition if its normalized roots
are eventually bounded below by some real constant strictly greater than one.
This formulation also includes sequences whose normalized roots tend to
`+∞`, which a real-valued conditional `liminf` cannot represent. -/
def GrowthCondition (a : ℕ → ℤ) : Prop :=
  ∃ c : ℝ, 1 < c ∧
    ∀ᶠ n in Filter.atTop, c ≤ (a n : ℝ) ^ (1 / 2 ^ n : ℝ)

/-- The series `∑ₙ 1 / (aₙ * aₙ₊₁)`. -/
noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

/-- Rapidly growing integer sequences give irrational reciprocal-pair sums
(established). -/
def mainIrrationality : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a → GrowthCondition a →
    Irrational (ErdosSeries a)

/-- Erdős's rapid-growth case (established). -/
def rapidGrowthCase : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a →
    (∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) →
    Irrational (ErdosSeries a)

/--
Claimed to hold (unrefereed): Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality whenever
limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n >=
c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists c>1,
eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. This records external mathematics; no
external Lean proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target
mainIrrationality is claimed to hold. Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality
whenever limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n
>= c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists
c>1, eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. Source: K. Barreto, J. Kang, S.-H. Kim, V.
Kovac, S. Zhang, Irrationality of rapidly converging series: a problem of Erdos and Graham,
arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442; T. Feng et al., Semi-Autonomous
Mathematics Discovery with Gemini: a case study on the Erdos problems, arXiv:2601.22401 (2026),
https://arxiv.org/abs/2601.22401; Erdos Problems #1051, https://www.erdosproblems.com/1051.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1051`.
-/
public theorem_wanted mainIrrationality_holds : mainIrrationality

/--
Claimed to hold (unrefereed): Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality whenever
limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n >=
c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists c>1,
eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. This records external mathematics; no
external Lean proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target
rapidGrowthCase is claimed to hold. Both targets hold. Barreto-Kang-Kim-Kovac-Zhang prove irrationality
whenever limsup a_n^{1/phi^n}=inf (Aletheia solved the original liminf a_n^{1/2^n}>1 case); a_n
>= c^{2^n} with c>1 gives a_n^{1/phi^n} -> inf. Lean details checked. GrowthCondition (exists
c>1, eventually c <= a_n^{1/2^n}) is liminf>1. Strict monotonicity over Z allows finitely many
nonpositive initial terms, which change the tsum only by a rational amount (1/0=0) without
affecting summability or irrationality of the positive tail. rapidGrowthCase follows: a_{n+1} >=
C a_n^2 with a_n -> inf gives liminf a_n^{1/2^n} > 1. Source: K. Barreto, J. Kang, S.-H. Kim, V.
Kovac, S. Zhang, Irrationality of rapidly converging series: a problem of Erdos and Graham,
arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442; T. Feng et al., Semi-Autonomous
Mathematics Discovery with Gemini: a case study on the Erdos problems, arXiv:2601.22401 (2026),
https://arxiv.org/abs/2601.22401; Erdos Problems #1051, https://www.erdosproblems.com/1051.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1051`.
-/
public theorem_wanted rapidGrowthCase_holds : rapidGrowthCase

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
