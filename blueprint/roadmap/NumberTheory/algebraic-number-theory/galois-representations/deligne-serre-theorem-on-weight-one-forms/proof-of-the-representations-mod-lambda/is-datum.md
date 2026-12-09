# A datum in the local-ring sense

`IsDatum O N ℓ k ε f a` says: `k ≥ 1`; the values of `ε`
lie in `O`; `f` is a modular form of type `(k, ε)` on `Γ₀(N)` (`ModularForm.HasNebentypus`) whose
`q`-coefficients lie in `O`; `f ≢ 0` modulo the maximal ideal `𝔪` of `O`; and `f` is an
eigenvector of the `T_p` modulo `𝔪` for the primes `p ∤ Nℓ`, with eigenvalues `a p` in the
residue field: the residue of `heckeCoeff N ε f p n` is `a p` times that of `a_n(f)`, for all `n`.

This is the local-ring version of the hypothesis of Deligne–Serre's Théorème 6.7 (§6.6); it is
that hypothesis for a number-field datum as in the module documentation.

## Sources

- Deligne–Serre, §6.6 and Théorème 6.7, pp. 521–522.
