# Different Pell indices select disjoint root sets

Fix a nonconstant nonsquare $D\in\mathbb C[t]$ admitting a fundamental solution $(u,v)$ of $u^2-Dv^2=1$, with $v\ne0$ of least possible degree. For each integer $n>1$, let $v_n^{\mathrm{new}}$ be the new part of the second coordinate of $(u,v)^n$ and let $\Psi_n(U)$ be the primitive cosine factor at index $n$ in the indeterminate $U$.

The roots of $v_n^{\mathrm{new}}$ are precisely those $\alpha\in\mathbb C$ for which

$$u(\alpha)=\cos(\pi r/n)\quad\text{for some integer }1\le r<n\text{ with }\gcd(r,n)=1.$$

For a fixed $n$, these cosine values are distinct, and the lists for two different indices $m,n>1$ are disjoint. The polynomial $\Psi_n$ has simple roots in $U$, and the new parts at different indices $>1$ have no common root as polynomials in $t$. Simplicity in $U$ does not require that $\Psi_n(u(t))$ have simple roots in $t$.

## Depends on

- [The polynomial Pell sequence from a fundamental solution](solution-sequence.md)
- [Factors appearing for the first time in a Pell solution](new-part.md)
- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)

## Proof depends on

- [Primitive cosine factors of the polynomial Pell sequence](new-pell-part-and-divisor-product.md)
- [Strict decrease of cosine on $[0,\pi]$](cosine-strict-decrease.md)

- [Injectivity of cosine on $[0,\pi]$](reduced-angles-and-simple-roots/cosine-injectivity.md)
- [Uniqueness of a fraction in lowest terms](reduced-angles-and-simple-roots/reduced-fractions.md)
- [Roots of a product of distinct monic linear factors](reduced-angles-and-simple-roots/linear-factor-roots.md)
- [Multiplication by a nonzero constant preserves the root multiset](reduced-angles-and-simple-roots/constant-multiple.md)
- [Evaluation of a composite polynomial proceeds from the inside out](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/evaluation-of-a-composite-polynomial-proceeds-fr/statement.md)

## Expansion

The required results are the distinctness of the cosine values indexed by fractions in lowest terms as in Kalaydzhieva, Lemmas 1.2–1.3, pp. 5–6, and the normalized new-part formula for $n>1$.

## Sources

- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://arxiv.org/pdf/2101.12180v1), arXiv:2101.12180v1, §1, Lemmas 1.2–1.3, pp. 5–6, and the new-part formula on p. 7.
- Nikoleta Kalaydzhieva, [*Properties of solutions to Pell’s equation over the polynomial ring*](https://doi.org/10.1090/proc/15994), Proc. Amer. Math. Soc. 150 (2022), no. 9, pp. 3771–3785 (not read; unverified).
