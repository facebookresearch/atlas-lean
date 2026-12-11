# Sparse-error LPN over large prime fields

Let `p` be a family of primes indexed by the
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

## Sources

- A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*, STOC 2021, IACR ePrint 2020/1003, arXiv:2008.09317, Definition 2.3. The source also requires the prime `p(λ)` to be efficiently computable from `λ`. This statement assumes only a prime family indexed by `λ`, as `Cslib.Crypto.PublicKey.Assumptions.DecisionLWE` takes its modulus family, so it is a more general predicate than the source's assumption.
