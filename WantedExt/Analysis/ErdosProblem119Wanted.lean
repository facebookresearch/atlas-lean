/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/119.lean` (google-deepmind/formal-conjectures, commit
d6021979ba13230b2a15645546926be31c669b09):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 119
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter Finset

namespace MathlibExt.Analysis.ErdosProblem119Wanted

/-! Source record `FC-ErdosProblem119`, ported from FormalConjectures
`ErdosProblems/119.lean` (`theorem erdos_119.parts.i/ii/iii`) and checked
against erdosproblems.com/119. `Complex`, `EReal.limsup`, and `Real.rpow`
are Mathlib's. All three `answer(True)` wrappers are elaborated to the
direct claims. Status: resolved true (parts i-ii: Wagner, Beck; part iii: claimed, unrefereed, GPT-5.6/Korsky). -/

/-- The degree-`n` unitary polynomial for the sequence `z`. -/
noncomputable def p (z : ℕ → ℂ) (n : ℕ) : ℂ → ℂ :=
  fun w => ∏ i ∈ range n, (w - z i)

/-- The sup norm of `p` on the unit circle. -/
noncomputable def M (z : ℕ → ℂ) (n : ℕ) : ℝ :=
  sSup {(‖p z n w‖) | (w : ℂ) (_ : ‖w‖ = 1)}

/-- Unbounded limsup, polynomial lower bounds, and the summed growth. -/
def conjecture : Prop :=
  (∀ (z : ℕ → ℂ) (_hz : ∀ i : ℕ, ‖z i‖ = 1),
    atTop.limsup (fun n => (M z n : EReal)) = ⊤) ∧
  (∀ (z : ℕ → ℂ) (_hz : ∀ i : ℕ, ‖z i‖ = 1),
    ∃ (c : ℝ) (_hc : c > 0), Infinite {n : ℕ | M z n > n ^ c}) ∧
  (∀ (z : ℕ → ℂ) (_hz : ∀ i : ℕ, ‖z i‖ = 1),
    ∃ (c : ℝ) (_hc : c > 0), ∀ᶠ n in atTop,
      ∑ k ∈ range n, M z k > n ^ (1 + c))

/--
Parts i-ii hold as published; part iii is claimed (unrefereed). (i) Wagner 1980: limsup M_n=inf. (ii) Beck 1991:
max_{n<=N} M_n > N^c, which forces M_n > n^c for infinitely many n. (iii) Korsky (with GPT-5.6
Pro) claimed to prove sum_{k<=N} M_k >> N^{5/4}/sqrt(log N) (later N^{3/2}); erdosproblems.com marks the
proof accepted as correct and upstream FormalConjectures marks all three parts solved with Lean
proofs. Statement is identical to upstream (0-indexed, sum over range n, harmless). Part (iii)
evidence is a site-accepted proof plus a third-party Lean proof, not a refereed paper. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: Erdos Problems #119 (edited 2026-09-08), https://www.erdosproblems.com/119; Erdos
Problems #119 proof claims, https://www.erdosproblems.com/forum/thread/119/proof-claims;
google-deepmind/formal-conjectures erdos_119.parts.i/ii/iii,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean;
J. Beck, The modulus of polynomials with zeros on the unit circle: a problem of Erdos, Annals of
Math. (1991) 609-651, https://www.erdosproblems.com/latex/119. Moved from
`OpenConjectures/Analysis/ErdosProblem119`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.ErdosProblem119Wanted
