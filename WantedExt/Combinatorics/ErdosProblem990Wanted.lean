/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 990
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem990Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-990`),
CC BY 4.0. -/
open Polynomial

/-- The argument of `z` moved from `Complex.arg`'s range `(-π, π]` to `[0, 2π)` by adding `2π` to
negative values. -/
noncomputable def normalizedArg (z : ℂ) : ℝ :=
  if z.arg < 0 then z.arg + 2 * Real.pi else z.arg

/-- The sum of the absolute values of the coefficients of `f` in degrees `0, ..., natDegree f`. -/
noncomputable def sumAbsCoeffs (f : Polynomial ℂ) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖

/-- The number of nonzero coefficients of `f` in degrees `0, ..., natDegree f`. -/
noncomputable def numNonZeroCoeffs (f : Polynomial ℂ) : ℕ :=
  ((Finset.range (f.natDegree + 1)).filter (fun i => f.coeff i ≠ 0)).card

/-- `sumAbsCoeffs f` divided by the square root of the product of the absolute values of the
constant and leading coefficients of `f`. -/
noncomputable def MParam (f : Polynomial ℂ) : ℝ :=
  sumAbsCoeffs f / Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

/-- The number of nonzero roots of `f`, counted with multiplicity, whose `normalizedArg` lies in the
closed interval `[a, b]`. -/
noncomputable def countArgsInInterval (f : Polynomial ℂ) (a b : ℝ) : ℕ :=
  (f.roots.filter (fun z => z ≠ 0 ∧ a ≤ normalizedArg z ∧ normalizedArg z ≤ b)).card

/-- There is a constant `C > 0` such that, for every complex polynomial `f` with nonzero constant
and leading coefficients and every `0 ≤ a ≤ b ≤ 2π`, the root count `countArgsInInterval f a b`
differs from `(b - a) / (2π) * natDegree f` by at most `C * √(n * log M)`, where `n =
numNonZeroCoeffs f` and `M = MParam f`. -/
def conjecture : Prop :=
  ∃ (C : ℝ), C > 0 ∧
    ∀ (f : Polynomial ℂ), (f.coeff 0 ≠ 0 ∧ f.leadingCoeff ≠ 0) →
      ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
        let n : ℝ := (numNonZeroCoeffs f : ℝ)
        let M : ℝ := MParam f
        let d : ℝ := (f.natDegree : ℝ)
        let cnt : ℝ := (countArgsInInterval f a b : ℝ)
        let len : ℝ := b - a
        |cnt - len / (2 * Real.pi) * d| ≤ C * Real.sqrt (n * Real.log M)

-- Carried source audit `UM-00002428-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): APSSV arXiv:2604.06609 Theorem 5.1: no absolute C with |N_f([alpha,beta)) -
(beta-alpha)d/2pi| <= C sqrt(nu(f) log M(f)); for each N there is f with nu(f)=N+2, M(f)<3 and a
positive real zero of multiplicity N+1. Lean uses closed [a,b]; take [0, pi/d]: count >= N+1,
prediction 1/2, while C sqrt((N+2) log 3) = O(sqrt N), so the local target fails for every C.
Lean root count uses f.roots with multiplicity and arg 0 for positive reals. Polarity refuted.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, Short proofs in combinatorics,
probability and number theory II, Theorem 5.1, https://arxiv.org/abs/2604.06609v1;
plby/lean-proofs Erdos990.lean (same bytes at 1268917 and 8822f7d),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos990.lean;
Erdos Problems #990, https://www.erdosproblems.com/990. Moved from
`OpenConjectures/Combinatorics/ErdosProblem990`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem990Wanted
