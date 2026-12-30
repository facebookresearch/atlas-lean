# ML-DSA (Dilithium) Signatures

[Power2Round](../power2-round.md) and [Decompose](../decompose.md) split each coefficient into high and low parts. The [joint rounding specification](../power2-round-decompose-spec.md) gives the bounds and the action on polynomials and vectors.

For an odd prime modulus $q$ and a positive even radix $\alpha = 2\gamma_2$ dividing $q-1$, the bucket count $m=(q-1)/\alpha$ satisfies $m\ge 2$ exactly when $q>2\alpha$. In the ML-DSA parameter sets, $m\in\{16,44\}$.

Source: ATLAS roadmap, [Power2Round, Decompose, HighBits and LowBits, first paragraph](https://github.com/facebookresearch/atlas-lean/blob/7fcd8a7a14fb9b5ede4a08bb1d3ae012672cf4dc/graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/post-quantum-signatures/ml-dsa-signatures/ml-dsa-decompositions.md#L3); National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), parameter-set table, $\gamma_2$ row (not read; unverified).

- [Reconstruction and uniqueness of the ML-DSA decompositions](ml-dsa-decomposition-properties.md)
- [MakeHint and UseHint](ml-dsa-hints.md)
- [The ML-DSA signature scheme](ml-dsa-scheme.md)
- [Correctness of ML-DSA](ml-dsa-correctness.md)
- [The number-theoretic transform of ML-DSA](ml-dsa-ntt.md)
- [Exhaustion probability of ML-DSA's matrix rejection sampler](ml-dsa-rejection-sampler-caps.md)
- [Simulation of ML-DSA signing attempts](ml-dsa-signing-simulation.md)
