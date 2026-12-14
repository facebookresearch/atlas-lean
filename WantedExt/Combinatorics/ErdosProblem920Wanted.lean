/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/920.lean` (google-deepmind/formal-conjectures, commit
05e1b3ba67b027383dd9ab4ebf392821ea6776ed):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 920
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Fin.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem920Wanted

/-! Source record `FC-ErdosProblem920`, ported from FormalConjectures
`ErdosProblems/920.lean` (`noncomputable def f`, `theorem erdos_920`,
`upper_bound`, `k_eq_3`, `lower_bound_k_eq_4`, `lower_bound_k_ge_5`) and
checked against erdosproblems.com/920. All five claims are conjoined into
one `conjecture`. Adaptations: upstream `chromaticNumber` is ℕ-valued, so
upstream `f` is ℕ-valued; here `chromaticNumber : ℕ∞`, so `.toNat` is
applied (faithful on finite graphs). Upstream `≫`/`≪` is restated as
`=O[atTop]` (Vinogradov notation is absent here). Status: resolved true
(Mattheus–Verstraete for `k = 4`, Bradač for `k ≥ 5`). -/

/-- `f_k(n)` is the maximum possible chromatic number of a graph with `n`
vertices which contains no `K_k`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  (sSup {m | ∃ (G : SimpleGraph (Fin n)) (_ : G.CliqueFree k),
    G.chromaticNumber = m}).toNat

/-- The Ramsey lower-bound question with the Graver–Yackel upper bound, the
`k = 3` asymptotic, and the `k = 4` / `k ≥ 5` lower bounds, conjoined. -/
def conjecture : Prop :=
  (∀ k : ℕ, k ≥ 4 → ∃ c > 0,
    (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) / Real.log n ^ c) =O[atTop]
      (fun n : ℕ ↦ ((f k n : ℝ)))) ∧
  (∀ (k : ℕ), k ≥ 3 →
    (fun n : ℕ ↦ ((f k n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * Real.log (Real.log n) / Real.log n) ^
        (1 - 1 / ((k : ℝ) - 1)))) ∧
  ((fun n : ℕ ↦ ((f 3 n : ℝ))) =Θ[atTop]
    (fun n : ℕ ↦ (((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)))) ∧
  ((fun n : ℕ ↦ (((n : ℝ) ^ (2 / 3 : ℝ) / Real.log n ^ (4 / 3 : ℝ)))) =O[atTop]
    (fun n : ℕ ↦ ((f 4 n : ℝ)))) ∧
  (∀ (k : ℕ), k ≥ 5 → ∃ c > 0,
    (fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) / Real.log n ^ c) =O[atTop]
      (fun n : ℕ ↦ ((f k n : ℝ))))

/--
Claimed to hold (unrefereed): All five conjuncts are established: (1) and (5) for k >= 5 from Bradač v3 via
r(k,m) -> f_k (a K_k-free graph on r(k,m)-1 vertices with independence number < m has chromatic
number >= (r(k,m)-1)/(m-1); interpolating n with the AKS upper bound gives n^(1-1/(k-1))/(log
n)^(2k-4) up to constants), and for k = 4 from Mattheus–Verstraete; (2) Graver–Yackel; (3) f_3
Theta bound; (4) Mattheus–Verstraete. Blocking fix: the registered Bradač source is
arXiv:2605.28793v1, whose abstract proves only r(s,k) >= k^(s-2+o(1)); that does NOT give the k
>= 5 conjunct. Cite v3. This records external mathematics; no external Lean proof was replayed
or imported by this migration. Source: Erdős Problems #920, https://www.erdosproblems.com/920;
Erdős Problems #986, https://www.erdosproblems.com/986; Erdős Problems #1104,
https://www.erdosproblems.com/1104; D. Bradač, Off-diagonal Ramsey numbers, arXiv:2605.28793v3,
https://arxiv.org/abs/2605.28793v3; S. Mattheus, J. Verstraete, The asymptotics of r(4,t),
arXiv:2306.04007, https://arxiv.org/abs/2306.04007. Moved from
`OpenConjectures/Combinatorics/ErdosProblem920`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem920Wanted
