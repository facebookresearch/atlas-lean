/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Analysis.Asymptotics.Defs

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.IdealCache.CacheComplexity

open Asymptotics Filter
open scoped Asymptotics

/-- A fixed RAM program has no cache parameters. A tunable program is specialized using the
cache size and line length, representing parameters set at compile time or at run time.
The tuning function need not attain an optimal miss count. -/
inductive Algorithm (Program : Type*) where
  | oblivious (program : Program)
  | aware (tune : Config → Program)

/-- The RAM program executed with the chosen cache parameters. -/
def Algorithm.program {Program : Type*} (algorithm : Algorithm Program) (C : Config) : Program :=
  match algorithm with
  | .oblivious p => p
  | .aware tune => tune C

/-- The cost model and terminology for finite completed RAM executions.
`execute p input` supplies one list of word addresses per unit-cost RAM instruction, preserving
issue order and repetitions; an instruction without data accesses supplies an empty list.
The executor is supplied independently of the cache configuration. -/
structure CostModel (Program : Type*) (execute : Program → List ℕ → List (List ℕ)) where
  work : Program → List ℕ → ℕ
  work_eq : ∀ (p : Program) (input : List ℕ),
    work p input = (execute p input).length
  cacheComplexity : Program → List ℕ → Config → ℕ
  cacheComplexity_eq : ∀ (p : Program) (input : List ℕ) (C : Config),
    cacheComplexity p input C = C.cacheMisses ((execute p input).flatMap id)
  tall : (ℕ → Config) → Prop
  tall_iff : ∀ (configs : ℕ → Config),
    tall configs ↔
      (fun i => ((configs i).lineWords : ℝ) ^ 2) =O[atTop]
        (fun i => ((configs i).cacheWords : ℝ))
  tall_lowerBound_iff : ∀ (configs : ℕ → Config),
    tall configs ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ i in atTop, c * ((configs i).lineWords : ℝ) ^ 2 ≤ (configs i).cacheWords
  cacheAware : Algorithm Program → Prop
  cacheAware_iff : ∀ (algorithm : Algorithm Program),
    cacheAware algorithm ↔ ∃ tune : Config → Program, algorithm = .aware tune
  cacheOblivious : Algorithm Program → Prop
  cacheOblivious_iff : ∀ (algorithm : Algorithm Program),
    cacheOblivious algorithm ↔ ∃ p : Program, algorithm = .oblivious p
  cacheOblivious_iff_not_cacheAware : ∀ (algorithm : Algorithm Program),
    cacheOblivious algorithm ↔ ¬cacheAware algorithm
  oblivious_program : ∀ (algorithm : Algorithm Program),
    cacheOblivious algorithm →
      ∀ (C D : Config), algorithm.program C = algorithm.program D
  oblivious_accesses : ∀ (algorithm : Algorithm Program),
    cacheOblivious algorithm →
      ∀ (input : List ℕ) (C D : Config),
        (execute (algorithm.program C) input).flatMap id =
          (execute (algorithm.program D) input).flatMap id

/-- Work, cache complexity, the tall-cache assumption, and cache awareness/obliviousness,
as specified by `CostModel`. For input size `n = input.length`, work counts unit-cost RAM
instructions, while cache complexity counts ideal-cache misses on the ordered word-access
sequence, starting from an empty cache. Costs are per completed input execution; an aggregation
over inputs of equal size must be chosen separately. For an aware algorithm, evaluate these
costs on `algorithm.program C`, its configuration-specialized RAM program.

Tallness means `Z = Ω(L²)` along a family indexed by natural numbers tending to infinity,
with a uniform positive constant in the eventual lower bound. A fixed oblivious program
contains no cache parameters and accesses the same words in the same order for every
configuration on a fixed input. The miss counts themselves may vary with the configuration.

Sources: M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, "Cache-oblivious algorithms",
FOCS 1999, pp. 285–297, §1 and Figure 1; H. Prokop, "Cache-oblivious algorithms", S.M. thesis,
MIT, 1999, §1, pp. 9–12, assumption (1.1) and Figure 1-1; the journal version in
ACM Transactions on Algorithms 8(1), Article 4, 2012, DOI: 10.1145/2071379.2071383. -/
def_wanted cacheComplexityModel (Program : Type*)
    (execute : Program → List ℕ → List (List ℕ)) : CostModel Program execute

end Cslib.Algorithms.Lean.IdealCache.CacheComplexity
