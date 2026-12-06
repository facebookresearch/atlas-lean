/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace Cslib.Crypto.Framework.LazySampling

/-- For a finite type with `N` elements, prescribing arbitrary values at `k` distinct inputs
leaves at most `N! / (N)_k` permutations, with equality when the prescribed values are distinct.
A uniformly random permutation satisfies the assignment with probability at most `1 / (N)_k`,
where `(N)_k` is `Nat.descFactorial N k`. Input injectivity implies `k ≤ N`.

Source: S. Chen and J. Steinberger, "Tight Security Bounds for Key-Alternating Ciphers",
EUROCRYPT 2014, LNCS 8441, pp. 327–350. -/
theorem_wanted randomPermutationExtendsPartialAssignment {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (x y : Fin k → α) (hx : Function.Injective x) :
    let N := Fintype.card α
    let E := Finset.univ.filter fun π : Equiv.Perm α => ∀ i, π (x i) = y i
    let p := winProb ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)).map
      fun π => decide (∀ i, π (x i) = y i))
    E.card ≤ N.factorial / N.descFactorial k ∧
      (Function.Injective y → E.card = N.factorial / N.descFactorial k) ∧
      p ≤ 1 / (N.descFactorial k : ℝ)

end Cslib.Crypto.Framework.LazySampling
