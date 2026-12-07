/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace Cslib.PromisePCPWanted

open MetaMathlibExt.ComplexityTheory

/-- **The promise class PromisePCP(r, q).** A pair of disjoint sets of binary strings belongs
exactly when it has a uniform, nonadaptive polynomial-time verifier using `O(r(n))` random bits
and `O(q(n))` proof queries, with perfect completeness and soundness at most `1/2`.
The coin-length schedule is polynomial-time computable in unary, making the verifier's total
running time polynomial in the input length. The asymptotic bounds are eventual bounds.
Acceptance probabilities are counts over all equally likely strings of the specified length;
proofs are arbitrary functions from natural-number positions to bits. There is no acceptance
condition outside the union of the yes- and no-instance sets.

For a language `L`, specialize the pair to `(L, Lᶜ)`. This gives the language class with perfect
completeness, soundness `1/2`, `O(r)` randomness and `O(q)` queries. The prerequisite
`Cslib.Complexity.Classes.PCP` instead uses exactly `r(n)` random bits, at most `q(n)` queries,
and completeness and soundness thresholds `2/3` and `1/3`.

Source: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge University
Press, 2008. -/
def_wanted promisePCP_wanted (rbound qbound : ℕ → ℕ) :
    { C : Set (Set (List Bool) × Set (List Bool)) //
      ∀ yes no : Set (List Bool),
        (yes, no) ∈ C ↔ Disjoint yes no ∧
          ∃ randomBits queryBound : ℕ → ℕ,
          ∃ queries : List Bool × List Bool → List ℕ,
          ∃ decide : List Bool × List Bool × List Bool → Bool,
            IsPolyTime (fun x : List Bool => List.replicate (randomBits x.length) false) ∧
            IsPolyTime queries ∧ IsPolyTime decide ∧
            Asymptotics.IsBigO Filter.atTop
              (fun n => (randomBits n : ℝ)) (fun n => (rbound n : ℝ)) ∧
            Asymptotics.IsBigO Filter.atTop
              (fun n => (queryBound n : ℝ)) (fun n => (qbound n : ℝ)) ∧
            (∀ (x : List Bool) (rand : Fin (randomBits x.length) → Bool),
              (queries (x, List.ofFn rand)).length ≤ queryBound x.length) ∧
            (∀ x ∈ yes, ∃ proof : ℕ → Bool,
              Set.ncard {rand : Fin (randomBits x.length) → Bool |
                decide (x, List.ofFn rand,
                  (queries (x, List.ofFn rand)).map proof) = true} =
                    2 ^ (randomBits x.length)) ∧
            (∀ x ∈ no, ∀ proof : ℕ → Bool,
              2 * Set.ncard {rand : Fin (randomBits x.length) → Bool |
                decide (x, List.ofFn rand,
                  (queries (x, List.ofFn rand)).map proof) = true} ≤
                    2 ^ (randomBits x.length)) }

end Cslib.PromisePCPWanted
