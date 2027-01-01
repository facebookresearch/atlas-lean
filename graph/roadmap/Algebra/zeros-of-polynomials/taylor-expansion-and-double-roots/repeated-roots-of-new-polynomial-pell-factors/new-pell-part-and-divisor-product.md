# Primitive cosine factors of the polynomial Pell sequence

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. For each integer $m>1$, let $\varphi$ be Euler’s totient function and define

$$\Psi_m(U)=2^{\varphi(m)}\prod_{\substack{1\le r<m\\\gcd(r,m)=1}}\left(U-\cos\frac{\pi r}{m}\right).$$

For $n>1$ the normalized new part of $v_n$ is $\Psi_n(u(t))$, and the whole second coordinate is

$$v_n(t)=v(t)\prod_{\substack{m\mid n\\m>1}}\Psi_m(u(t)).$$

The first factor is $v$ itself, not an instance of the displayed cosine product with $m=1$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md), for the two conjugate powers.
- [$e^{2\pi i/n}$ is a primitive n-th root of unity](../../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/zeta-is-primitive-root.md)
- [Linear factors of $X^n-1$ at roots of unity](linear-factors-at-roots-of-unity.md), for the difference of powers.
- [Counting the distinct $n$-th roots of unity](count-of-distinct-roots-of-unity.md), for the exponent when clearing the denominator.
- [Roots of unity grouped by exact order](union-by-exact-order.md), for the divisor index set.
- [Disjointness of the sets of primitive roots](disjoint-primitive-root-sets.md), to prevent double counting.
- [Product over a finite disjoint union](product-over-disjoint-fibers.md), to group the factors.
- [Modified cyclotomic polynomial over an integral domain](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md), for the product attached to each order.
- [Reduced exponents of complex primitive roots](reduced-exponents-of-primitive-roots.md), to enumerate the roots of a given order.
- [Distinct powers below the order](distinct-powers-below-the-order.md), for injectivity of the parametrization.
- [Reindexing a finite product by a bijection](reindex-a-finite-product.md), for the reduced exponents and the two halves of their range.
- [Coprimality of a reflected residue](coprime-reflection.md), for the map $r\mapsto m-r$.
- [Splitting a product by a predicate](split-a-finite-product.md), for the split at $2r<m$ when $m>2$.
- [A primitive second root of unity](root-of-order-two.md), for the unpaired term at $m=2$.
- [The cosine of $\pi/2$](cosine-half-pi.md), for its cosine value.
- [Addition law for the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Equality of unit-circle exponentials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Value of the complex exponential at zero](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Complex cosine](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)
- [Complex cosine on the real axis](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Double angle for the complex cosine](double-angle-complex-cosine.md), for the sum of the two conjugate roots.
- [Cosine of a supplementary angle](cosine-reflection.md), for the signs in a pair.
- [Strict decrease of cosine on $[0,\pi]$](cosine-strict-decrease.md), to separate reduced angles from each other and from the endpoints.

## Expansion

Pass from the linear factors of $X^n-1$ to the difference of the two conjugate Pell powers. Separate the factor of order one before grouping the rest. Treat order two on its own. For each larger order, match the factors indexed by $r$ and $m-r$ and track the power of two in the normalization.

For the new part, separate first occurrence from multiplicity. Account for the roots of $v$ as well as those above reduced angles at earlier indices, and keep the full multiplicity after substitution of $u(t)$.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), arXiv:2101.12180v1, introduction, p. 2 (new factors with multiplicity); §1, p. 4 and (3)–(4), p. 5 (conjugate powers and the divisor product); Lemma 1.1 and proof, p. 5 (order two and the pairing); Lemmas 1.2–1.3, pp. 5–6 (the cosine factors and disjointness); paragraph after Theorem 1.4, p. 7 (the normalized new part).
- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://doi.org/10.1090/proc/15994), Proc. Amer. Math. Soc. 150 (2022), no. 9, pp. 3771–3785 (not read; unverified).
