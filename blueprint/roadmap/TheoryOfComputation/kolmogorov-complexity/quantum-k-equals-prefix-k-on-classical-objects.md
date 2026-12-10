# Quantum K equals prefix K on classical objects

This page compares quantum Kolmogorov complexity with classical prefix complexity on classical objects. These are the natural numbers and the finite binary strings, viewed as vectors of the standard basis.

Classical objects are the natural numbers or finite binary strings. An $n$-bit string $x$ is the vector $|x\rangle$ of the standard classical basis $\{0,1\}^n$ of the $2^n$-dimensional Hilbert space, and $U$ computes it directly from a classical program. Quantum Kolmogorov complexity is $K(|x\rangle\mid y)=K_U(|x\rangle\mid y)$ for the reference universal quantum Turing machine $U$. Classical prefix complexity $K(x\mid y)$ is the length of a shortest program from which a reference universal prefix machine computes $x$ given $y$. A prefix machine reads its program tape only from left to right, so its halting programs form a prefix-free set. The dimension of the Hilbert space is given conditionally when $n$ is supplied as the auxiliary input.

**Theorem.** For the reference complexity $K$ above, with the dimension of the Hilbert space given conditionally, on classical objects quantum Kolmogorov complexity coincides with classical prefix complexity up to an additive constant.

## Depends on

- [Kolmogorov complexity](k.md)
- [Quantum Kolmogorov complexity of a pure state](quantum-kolmogorov-complexity-of-a-pure-state.md)

## Proof depends on

- [Consistency of quantum Kolmogorov complexity](consistency-of-quantum-kolmogorov-complexity.md)

## Sources

- Paul M. B. Vitányi, "Quantum Kolmogorov Complexity Based on Classical Descriptions", *IEEE Transactions on Information Theory*, 2001, https://doi.org/10.1109/18.945258; numbering from arXiv:quant-ph/0102108v2 (Corollary 1, Section 'Consistency with Classical Complexity').
