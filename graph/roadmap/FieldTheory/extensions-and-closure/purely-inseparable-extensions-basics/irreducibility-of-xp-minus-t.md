# Irreducibility of $x^p - t$ when $t$ has no $p$th root

Let $p$ be a [prime number](../../../NumberTheory/primes-primality/prime-number.md), let $F$ be a [field](../../../Algebra/rings-and-fields/field.md) of [characteristic](../algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $p$, and let $t \in F$ be an element for which there is no $u \in F$ with $u^p = t$. Then the [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $x^p - t \in F[x]$ is [irreducible](../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-in-projective-coordinates/irreducible-polynomial.md) over $F$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Characteristic of a field](../algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Prime number](../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible polynomial](../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-in-projective-coordinates/irreducible-polynomial.md)

## Proof depends on

- A factorization $x^p - t = fg$ with both factors of degree below $p$, the derivative relation $f'g + fg' = 0$, and the degree comparison (Stacks Project, Fields, proof of Lemma 9.14.2, Tag 09HF).


## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1616-L1633), [Tag 09HF](https://stacks.math.columbia.edu/tag/09HF), Lemma 9.14.2 and proof.
