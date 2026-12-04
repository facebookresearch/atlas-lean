---
declaration: theorem
---

# Every same-level corner has the required small norm

For $a,b\in D_n$, every stage corner $Q_{a;b}x^m$ has norm $Q_n^{-1}$, and therefore $\|X_{a;b}\|=Q_n^{-1}$.

## Proof sketch

If $m\le n$, the corner is a flat scalar of modulus $Q_n^{-1}$, a matrix unit and a unitary tail. If $m>n$, extract the fixed prefix scalar $Q_{n-1}^{-1}$; current row-column phases leave $q_n^{-1}O_{n+1}^m$. Apply the amplification norm identity to the nonzero outer Hilbert tail, and then the diagonal norm identity.

## Depends on

- [Mixed prefix-corner families](../tensor-certificate-construction/mixed-corner-families.md)

## Proof depends on

- [Flat entry magnitudes of the finite kernels](../tensor-certificate-construction/finite-kernel-entry-magnitude.md)
- [Controlled-Hadamard factorization proves unitarity](../tensor-certificate-construction/controlled-hadamard-unitarity.md)
- [Strict matrix equivalence preserves the two norms](../matrix-and-hilbert-foundations/strict-matrix-equivalence.md)
- [Diagonal operator lifts and compressions](../matrix-and-hilbert-foundations/diagonal-operator-lift.md)
- [Norm of orthogonal Hilbert block amplifications](../corner-and-trace-estimates/orthogonal-tail-block-norms.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Condition(ii),(5.2)–(5.3), full proof printed pp104–105.
