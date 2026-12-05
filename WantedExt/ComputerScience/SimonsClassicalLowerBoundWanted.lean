/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Classical lower bound for Simon's problem

Every bounded-error classical randomized query algorithm for Simon's problem needs
`Ω(2 ^ (n / 2))` whole-value oracle queries in the worst case as `n → ∞`.

For a positive `n`, the promise is that `f : ({0,1} ^ n) → ({0,1} ^ n)` satisfies
`f x = f y` iff `y ∈ {x, x ⊕ s}` for an unknown nonzero `s`. One query asks an `x` and
receives the full `n`-bit `f x`. A randomized algorithm is a distribution over adaptive
deterministic oracle algorithms (`Cslib.Crypto.Framework.OracleComp`), chosen independently
of `f`; its query bound is the maximum over its support
(`Cslib.Crypto.Framework.FreeM.IsQueryBounded`). Success with probability at least `2 / 3`
for every promised input forces the bound above, counting queries only.
-/

@[expose] public section

namespace Cslib.Crypto.Simon

open Cslib.Crypto.Framework

/-- Pointwise xor of two `n`-bit strings. -/
def xorVec {n : ℕ} (x s : Fin n → Bool) : Fin n → Bool :=
  fun i => x i ^^ s i

/-- Simon's promise: `s` is nonzero and `f x = f y` iff `y` is `x` or `x ⊕ s`. -/
def SimonsPromise {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool))
    (s : Fin n → Bool) : Prop :=
  s ≠ (fun _ => false) ∧ ∀ x y, f x = f y ↔ (y = x ∨ y = xorVec x s)

/-- **Classical lower bound for Simon's problem.** There is a constant `c > 0` such that, for
all large `n`, every distribution `A` over adaptive deterministic oracle algorithms whose
support is `q`-query-bounded and which outputs the hidden shift `s` with probability at
least `2 / 3` for every `f` satisfying Simon's promise needs `q ≥ c * √(2 ^ n)`, i.e.
`Ω(2 ^ (n / 2))` whole-value classical queries in the worst case as `n → ∞`.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §3.1 (promise
and whole-value oracle queries) and §3.3.2 (classical lower bound),
https://arxiv.org/pdf/1907.09415v6. -/
public theorem_wanted classical_query_lower_bound :
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (A : PMF (OracleComp (Fin n → Bool) (Fin n → Bool) (Fin n → Bool))) (q : ℕ),
      (∀ a ∈ A.support, FreeM.IsQueryBounded q a) →
      (∀ (s : Fin n → Bool) (f : (Fin n → Bool) → (Fin n → Bool)),
        SimonsPromise f s → 2 / 3 ≤ ((A.map fun a => a.run f) s).toReal) →
      c * Real.sqrt (2 ^ n) ≤ (q : ℝ)

end Cslib.Crypto.Simon

end
