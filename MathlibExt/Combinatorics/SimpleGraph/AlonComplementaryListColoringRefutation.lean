/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/753.lean` (google-deepmind/formal-conjectures, commit
a7daf4f79d12490e88adee51e51ce0fac3b24bd7):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.AlonComplementaryListColoring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Alon's refutation of Erdős Problem 753

Source record `FC-ErdosProblem753`, ported from FormalConjectures
`ErdosProblems/753.lean` (`theorem erdos_753` and its `alon` variant) and
checked against erdosproblems.com/753. `SimpleGraph.IsListColorable` is
MathlibExt's; the list chromatic number is its `sInf`. Alon's upper bound
of order `√(n log n)` disproves the `n^{1/2+c}` lower bound.
-/

@[expose] public section

open Filter Real SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem753Wanted

/-- An `n^{1/2+c}` lower bound holds (disproved). -/
def lowerBoundClaim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
    (n : ℝ) ^ ((1 : ℝ) / 2 + c) <
      (listChromaticNumber G : ℝ) + (listChromaticNumber Gᶜ : ℝ)

/-- Its disproof (companion). -/
def disprovedLowerBound : Prop := ¬ lowerBoundClaim

/-- **Alon's refutation of Erdős Problem 753.** For each real `c > 0`, there exist a positive
integer `n` and a simple graph `G` on `Fin n` whose list chromatic number plus that of its
complement is at most `n ^ (1/2 + c)`, refuting the proposed strict lower bound.

The proof uses Alon's upper bound of order `√(n log n)`, which is below `n ^ (1/2 + c)`
for all sufficiently large `n` when `c > 0`.

Source: N. Alon, *Choice numbers of graphs: a probabilistic approach*, Combinatorics,
Probability and Computing 1 (1992), 107–114, Corollary 1.2; see also
[Erdős Problem 753](https://www.erdosproblems.com/753). -/
theorem lowerBoundClaim_refuted : ¬ lowerBoundClaim := by
  rintro ⟨c, hc, hlower⟩
  obtain ⟨C, hC, halon⟩ := alonUpperBound_holds
  have hgrowth := ((isLittleO_log_rpow_rpow_atTop (1 / 2) hc).const_mul_left C).eventuallyLE
  obtain ⟨n, hn, hle⟩ := ((eventually_ge_atTop (2 : ℕ)).and hgrowth.natCast_atTop).exists
  have hnpos : 0 < n := by omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hnpos)
  have hle' : C * log (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ c := by
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ C * log (n : ℝ) ^ ((1 : ℝ) / 2)),
      Real.norm_of_nonneg (rpow_nonneg hnreal.le c)] using hle
  obtain ⟨G, hG⟩ := halon n hn
  refine (not_lt_of_ge (hG.trans ?_)) (hlower n hnpos G)
  rw [mul_rpow hnreal.le hlog, rpow_add hnreal, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hle' (rpow_nonneg hnreal.le _)

end MathlibExt.GraphTheory.ErdosProblem753Wanted
