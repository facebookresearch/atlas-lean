/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.PrimeFin
public import MathlibExt.NumberTheory.ModularForms.CuspFormConj
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0

@[expose] public section

open CongruenceSubgroup

namespace CuspForm

/-- **Atkin and Lehner's main lemma.** Let `N ≥ 1`, let `k` be an integer, and let
`f ∈ S_k(Γ₀(N))` have zero Fourier coefficient at every index coprime to `N`.
Then there are cusp forms `g_p ∈ S_k(Γ₀(N / p))`, one for each distinct prime divisor
`p` of `N`, such that `f = ∑ p, g_p ∣[k] diag(p, 1)`. In particular, `f` is old.
The slash action is the one used by `rescaleLin`, with factor `p^(k - 1)`.

Source: D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131,
§2, Theorem 1 and its proof (https://arxiv.org/abs/math/9903131). -/
public theorem_wanted exists_sum_rescaleLin_prime_of_qCoeff_eq_zero
    (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k)
    (hcoeff : ∀ n : ℕ, n.Coprime N → ModularFormClass.qCoeff f n = 0) :
    (∃ g : (p : ↥N.primeFactors) → CuspForm (Gamma0 (N / (p : ℕ))) k,
      f = ∑ p : ↥N.primeFactors,
        rescaleLin (dvd_of_eq (Nat.mul_div_cancel'
          (Nat.dvd_of_mem_primeFactors p.property))) k (g p)) ∧
      f ∈ oldSubmoduleGamma0 N k

end CuspForm
