# Simple roots outside the unit circle for prime-power trinomials

Let $p$ be a positive prime, let $k\ge2$ and $n>m\ge1$ be integers, and choose $\epsilon_1,\epsilon_2\in\{-1,1\}$ independently. Set

$$f(X)=X^n+\epsilon_1 X^m+\epsilon_2 p^k.$$

This polynomial is separable over $\mathbb Q$. Every complex root $z$ of $f$ is simple and satisfies $|z|>1$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Coprimality test for polynomial separability](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md), for separability as the absence of a repeated root.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for the lower bound $p^k\ge4$.
- [The discriminant of a monic trinomial](trinomial-discriminant.md), with $a=\epsilon_1$ and $b=\epsilon_2p^k$ in $\mathbb Q$.
- [Multiplicativity of absolute value](../../../ordered-algebraic-structures/ordered-rings-and-fields/multiplicativity-of-absolute-value/statement.md), for comparing the magnitudes of the two terms in the discriminant formula over $\mathbb Q$.
- [Order compatibility for semirings](../../../ordered-algebraic-structures/ordered-rings-and-fields/order-compatibility-for-semirings/statement.md), for bounding products of nonnegative factors in the discriminant and powers of a modulus at most one.
- [Nonzero discriminant and separability of a monic polynomial](discriminant-and-separability.md), for separability over $\mathbb Q$ and simplicity of the roots.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §2, item 4, for splitting over $\mathbb C$.
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md), for the triangle inequality and the scaling law on $\mathbb C$ as a vector space over itself.

Koley–Reddy use the trinomial discriminant recalled in Theorem 3.1 to exclude a repeated root. The modulus bound is separate: at a root of modulus at most one, the triangle inequality would give $p^k=|z^n+\epsilon_1z^m|\le2$.

## Related results

- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md)

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, §3, Theorems 3.2 and 3.3, p. 118, under the hypotheses at the start of that section.
- Richard G. Swan, [*Factorization of polynomials over finite fields*](https://msp.org/pjm/1962/12-3/pjm-v12-n3-p27-s.pdf), *Pacific Journal of Mathematics* 12 (1962), no. 3, 1099–1106, §4, Theorem 2, p. 1105, for the discriminant formula.
- Biswajit Koley and A. Satyanarayana Reddy, [*Survey on irreducibility of trinomials*](https://arxiv.org/pdf/2012.07568v1), arXiv:2012.07568v1 (2020), §4, p. 19, for the discriminant test for separability over $\mathbb Q$.
- Pinned Mathlib: [comparison of positive powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L593-L598 "pow_lt_pow_left₀"), [the triangle inequality for complex numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L48-L55 "Complex.norm_add_le'"), [the modulus of a power](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L88-L89 "Complex.norm_pow") and [the bound for powers of a number in the unit interval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean#L441-L442 "pow_le_one₀").
