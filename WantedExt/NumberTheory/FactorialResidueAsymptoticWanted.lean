/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Density of factorial residues modulo primes

Source: https://www.erdosproblems.com/478; [ErGr80, p.96].
A_p consists of the distinct residues k! modulo p for 1≤k<p. The proposition
is the affirmative case of the asymptotic-density question |A_p|~(1-1/e)p.
It supplies no proof or answer. Only prime p tend to infinity; composite and
zero inputs of the helper do not extend the source's target domain.
Full original bibliography, including URL-less references: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://arxiv.org/abs/2608.01781v1
* https://github.com/google-deepmind/formal-conjectures/blob/c892fcbc758f2d978f0f66dbad124bd454b2d619/FormalConjectures/ErdosProblems/478.lean
* https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf
-/

namespace MathlibExt.NumberTheory.FactorialResidueAsymptoticWanted

/-- The distinct factorial residues from the range `1 ≤ k < p`. -/
def factorialResidues (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).image fun k => k.factorial % p

/-- As `p` tends to infinity through the primes, `(factorialResidues p).card / p` tends to
`1 - 1 / e`: the affirmative answer to Erdős Problem 478, `|A_p| ∼ (1 - 1/e) p`. -/
def factorial_residue_density_limit : Prop :=
  Filter.Tendsto (fun p : ℕ => ((factorialResidues p).card : ℝ) / (p : ℝ))
    (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
    (nhds (1 - 1 / Real.exp 1))

/-- As `p` tends to infinity through the primes, `(factorialResidues p).card / p` tends to
`1 - 1 / e`: the affirmative answer to Erdős Problem 478, `|A_p| ∼ (1 - 1/e) p`.

Moved from `OpenConjectures/NumberTheory/FactorialResidueAsymptotic`. -/
public theorem_wanted factorial_residue_density_limit_holds : factorial_residue_density_limit

end MathlibExt.NumberTheory.FactorialResidueAsymptoticWanted
