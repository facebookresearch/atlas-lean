# Pole order of the hyperbolic sine quotient

Let $h(z)=\sinh(z)/z^4$ for nonzero complex $z$, with $\sinh(z)=(e^z-e^{-z})/2$. The isolated singularity of $h$ at zero is a pole of order three.

## Depends on

- [Complex hyperbolic sine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Isolated singularity, removable singularity, pole and essential singularity](../isolated-singularity-and-its-types.md)
- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md)
- [Order of a meromorphic function at a point](../meromorphic-order-at.md)

## Proof depends on

- [Laurent expansion of the hyperbolic sine quotient](laurent-expansion-of-the-hyperbolic-sine-quotient.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Laurent-series classification of isolated singularities](../laurent-series-classification-of-isolated-singularities.md)
- [Order of a meromorphic function as a local factorisation](../../local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md)

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, version released in 2024, ISBN 978-0-6485736-0-9, chapter 5, [Classification of Singularities, Poles](https://complex-analysis.com/content/classification_of_singularities.html#section2), third worked quotient after Figures 1–3, [fixed text of the pole criterion](https://github.com/complex-analysis/complex-analysis.github.io/blob/a0d6e6303888eaff025667351bb0a4e4c6579579/content/classification_of_singularities.html#L140-L149) and [the order of the third pole](https://github.com/complex-analysis/complex-analysis.github.io/blob/a0d6e6303888eaff025667351bb0a4e4c6579579/content/classification_of_singularities.html#L215-L221), checked 18 December 2026.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §9.1, Corollary 9.1.7, p. 141 and Proposition 9.1.10(b) with its proof, pp. 142–143: the finite principal part is nonzero and the most negative exponent determines the order.
- Pinned Mathlib: [`meromorphicOrderAt_eq_int_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L97-L98 "meromorphicOrderAt_eq_int_iff") for the local factorization convention, not the calculation for this quotient.
