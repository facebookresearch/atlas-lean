/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.SparseErrorLPN
public import MathlibExt.Computability.Complexity
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Cslib.Crypto.SparseErrorLPN

/-- **Sparse-error LPN over large prime fields.** Let `p` be a family of primes indexed by the
security parameter `λ`, with `p λ` a `λ`-bit prime. For dimension `ℓ`, polynomially many samples
`n`, and `0 < δ < 1`, the pairs `(A, sA + e)` and `(A, u)` over `ZMod (p λ)` are computationally
indistinguishable. The matrix `A`, secret `s`, and comparison vector `u` are uniform; errors are
independent of `A` and `s` and have independent coordinates with law `errorMass`:
`(1 - ℓ^(-δ))` times a point mass at zero plus `ℓ^(-δ)` times uniform on all of `ZMod (p λ)`.

The experiments are indexed by dimension `ℓ = k + 1`, with security parameter
`λ = bitLength k` tending to infinity, polynomially related to the dimension in both directions
(`hdim`, `hpoly`). Both experiments at index `k` use the same prime `p (bitLength k)`.
Distinguishers are uniform randomized polynomial-time functions of the transcript encoding and
any polynomial number of independent fair coin bits; advantage is negligible in `ℓ`. The wanted
declaration records the hardness assumption, without proving it.

Source: A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317, Definition 2.3. The source
also requires the prime `p(λ)` to be efficiently computable from `λ`. This statement assumes only
a prime family indexed by `λ`, as `Cslib.Crypto.PublicKey.Assumptions.DecisionLWE` takes its
modulus family, so it is a more general predicate than the source's assumption. -/
theorem_wanted sparseErrorLPN (p bitLength : ℕ → ℕ)
    (samples bitsBound dimBound : Polynomial ℕ)
    (hp : ∀ sec, (p sec).Prime) (_hbitLength : ∀ k, 2 ≤ bitLength k)
    (_hbits : ∀ sec, 2 ≤ sec → 2 ^ (sec - 1) ≤ p sec ∧ p sec < 2 ^ sec)
    (_hlarge : Filter.Tendsto bitLength Filter.atTop Filter.atTop)
    (_hpoly : ∀ k, bitLength k ≤ bitsBound.eval (k + 1))
    (_hdim : ∀ k, k + 1 ≤ dimBound.eval (bitLength k))
    (δ : ℝ) (_hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (ν : (k : ℕ) → PMF (Fin (samples.eval (k + 1)) → ZMod (p (bitLength k))))
    (_hν : ∀ k e, ν k e = ∏ i, errorMass (p (bitLength k)) (k + 1) δ (e i)) :
    ∀ (coins : Polynomial ℕ) (D : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime D →
      ∀ c : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        |((distinguish (p (bitLength k)) (bitLength k) (k + 1) (samples.eval (k + 1))
            (coins.eval (k + 1)) D
            (realExperiment (p (bitLength k)) (k + 1) (samples.eval (k + 1))
              (hp (bitLength k)) (ν k))) true).toReal -
          ((distinguish (p (bitLength k)) (bitLength k) (k + 1) (samples.eval (k + 1))
            (coins.eval (k + 1)) D
            (idealExperiment (p (bitLength k)) (k + 1) (samples.eval (k + 1))
              (hp (bitLength k)))) true).toReal| ≤
          1 / ((k + 1 : ℕ) : ℝ) ^ c

end Cslib.Crypto.SparseErrorLPN

end
