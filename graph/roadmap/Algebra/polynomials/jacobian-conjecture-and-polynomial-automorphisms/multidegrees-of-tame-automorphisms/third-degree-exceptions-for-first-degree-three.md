# Exceptional third degrees when the first coordinate has degree three

Let $q>3$ be prime and let $d\ge q$ be an integer. Consider polynomial automorphisms of $\mathbb C^3$ obtained by composing invertible linear maps and triangular maps $(x,y,z)\mapsto(x,y+f(x),z+g(x,y))$ with $f\in\mathbb C[x]$ and $g\in\mathbb C[x,y]$. For any such tame automorphism $F$, take the total degrees of $F_1,F_2,F_3$ in that order.

There exists such an $F$ with degree triple $(3,q,d)$ if and only if

$$
d\notin\left\{2q-3j:\; j\in\mathbb Z,\quad 1\le j\le\left\lfloor\frac q3\right\rfloor\right\}.
$$

Thus the displayed set gives the excluded third degrees in the specified range $d\ge q$.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md)
- [Total degree of a multivariate polynomial](../../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md), for the three coordinates in order.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- Karaś, §1 (p. 1), for tameness and the ordered multidegree of a polynomial automorphism.

## Proof depends on

- [Two prime coordinate degrees of a tame polynomial automorphism](prime-pair-criterion-for-tame-multidegrees.md) (Theorem 1, p. 1) identifies the admissible third degrees here with the elements of $3\mathbb Z_{\ge0}+q\mathbb Z_{\ge0}$ in the stated range.
- [Sylvester's coin theorem](../../../../NumberTheory/numerical-semigroups/sylvester-s-coin-theorem/sylvester-coin-theorem.md), for the number of gaps among all nonnegative integers with generators $3$ and $q$.

## Sources

- Marek Karaś, [*Tame automorphisms of $\mathbb C^3$ with multidegree of the form $(p_1,p_2,d_3)$*](https://doi.org/10.4064/ba59-1-4), *Bull. Pol. Acad. Sci. Math.* **59** (2011), no. 1, 27–32. Locators refer to [arXiv:0904.1266v1](https://arxiv.org/pdf/0904.1266v1): §1, multidegree, tame generators and Theorem 1, p. 1; Theorem 2 (Sylvester), p. 2; §3, Theorem 6 and proof, p. 4.
