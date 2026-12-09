/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1190.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1190
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter Real

open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem1190Wanted

/-! Source record `FC-ErdosProblem1190`, ported from FormalConjectures
`ErdosProblems/1190.lean` (`theorem erdos_1190` and its four variants)
and checked against erdosproblems.com/1190. The FC-only scale `scaleL`
(from FC's `FormalConjecturesForMathlib`, absent from MathlibExt) is
inlined. The sharp estimate is the target `sharpEstimate` (established);
the Mirsky–Newman, vanishing, and BFV components are unregistered
companions. Status: claimed to hold (unrefereed) (site: SOLVED (LEAN); via [202] by
GPT-5.4 Pro; de la Bretèche–Ford–Vandehey [BFV13]). -/

/-- The scale `L(m) = exp(√(log m · log log m))` (FC-only helper, inlined). -/
noncomputable def scaleL (n : ℕ) : ℝ := exp (sqrt (log n * log (log n)))

/-- `ε_m`: the supremum of reciprocal sums over disjoint-congruence families. -/
noncomputable def eps (m : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
    (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
    (∑ n ∈ S, (n : ℝ)⁻¹) = s}

/-- The sharp estimate `ε_m = L(m)^{-1+o(1)}` (established). -/
def sharpEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    scaleL m ^ (-1 - ε : ℝ) < eps m ∧ eps m < scaleL m ^ (-1 + ε : ℝ)

/-- The Mirsky–Newman bound `ε_m < 1` (companion, established). -/
def mirskyNewman : Prop :=
  ∀ (m : ℕ) (_hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ),
    (∀ n ∈ S, m < n) →
    (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) →
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1

/-- Vanishing: `ε_m → 0` (companion, established). -/
def vanishing : Prop :=
  Tendsto eps atTop (𝓝 0)

/-- The BFV lower bound (companion, established). -/
def lowerBoundBFV : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    scaleL m ^ (-1 - ε : ℝ) < eps m

/-- The BFV upper bound (companion, established). -/
def upperBoundBFV : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    eps m < scaleL m ^ (-(sqrt 3 / 2) + ε : ℝ)

/--
Claimed to hold (unrefereed): erdosproblems.com/1190 (status solved (Lean)) records eps_m = L(m)^{-1+o(1)} via
the resolution of #202 and the BFV reduction. The pinned plby Erdos1190.lean proves
erdos1190_main: for all eps>0, eventually Lscale(-(1+eps)) <= eps_m <= Lscale(-(1-eps)), with
eps_m the sSup of reciprocal sums over finite moduli sets > m with pairwise disjoint residue
classes, the same set as the local eps; it imports the sorry-free Erdos202.lean (axioms recorded
as propext/choice/Quot.sound). Local strict inequalities follow by applying it at eps/2 since
L(m) -> infinity. Polarity is claimed to hold. Neither file compiled here; the #202 proof is AI-generated and
unrefereed. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: Erdos Problems #1190, https://www.erdosproblems.com/1190; Erdos
Problems #202, https://www.erdosproblems.com/202; plby/lean-proofs Erdos1190.lean at 8822f7d
(imports Erdos202.lean at the same commit),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos1190.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1190`.
-/
public theorem_wanted sharpEstimate_holds : sharpEstimate

end MathlibExt.NumberTheory.ErdosProblem1190Wanted
