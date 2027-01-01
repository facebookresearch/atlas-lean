# Two prime coordinate degrees of a tame polynomial automorphism

For a polynomial automorphism $F=(F_1,F_2,F_3)$ of $\mathbb C^3$, the multidegree is the **ordered** triple $(\deg F_1,\deg F_2,\deg F_3)$, where each entry is the total degree of its coordinate polynomial. Call $F$ tame if it is a finite composition of invertible complex linear maps and triangular maps of the form

$$
(x,y,z)\longmapsto \bigl(x,\;y+f(x),\;z+g(x,y)\bigr),\qquad f\in\mathbb C[x],\quad g\in\mathbb C[x,y].
$$

Let $p_1,p_2$ be primes with $3\le p_1<p_2$, and let $d$ be an integer with $d\ge p_2$. There exists a tame polynomial automorphism of $\mathbb C^3$ with multidegree $(p_1,p_2,d)$ if and only if

$$
d=a p_1+b p_2\qquad\text{for some }a,b\in\mathbb Z_{\ge0}.
$$

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial coordinate maps and composition by substitution.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for the hypotheses on the first two degrees.
- [Total degree of a multivariate polynomial](../../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md), applied to the coordinates in order.
- Karaś, §1 (p. 1) (not read; unverified), for the multidegree and the tame generators.

## Proof depends on

- [Constructing a tame automorphism with two prime coordinate degrees](constructing-a-tame-prime-degree-triple.md), for the realizable triples.
- [Gaps in the two-generator semigroup exclude elementary reductions](gaps-exclude-elementary-reductions.md), for all three choices of the coordinate to be reduced.
- The Shestakov–Umirbaev reduction theorem, recalled by Karaś as Theorem 5 (p. 3) (not read; unverified): a tame automorphism with coordinate degree sum greater than three admits an elementary reduction or a reduction of type I–IV.
- The degree conditions for types I–IV exclude those four types for the triples in the statement. See Shestakov–Umirbaev, *The Nagata automorphism is wild*, *Proc. Natl. Acad. Sci. USA* **100** (2003), no. 22, 12561–12563, Definitions 2–4 (not read; unverified), as applied by Karaś on p. 3 (not read; unverified).

## Related

- [Exceptional third degrees when the first coordinate has degree three](third-degree-exceptions-for-first-degree-three.md), for the explicit gaps when $p_1=3$.

## Sources

- Marek Karaś, [*Tame automorphisms of $\mathbb C^3$ with multidegree of the form $(p_1,p_2,d_3)$*](https://doi.org/10.4064/ba59-1-4), *Bull. Pol. Acad. Sci. Math.* **59** (2011), no. 1, 27–32. Locators refer to [arXiv:0904.1266v1](https://arxiv.org/pdf/0904.1266v1): definitions and Theorem 1, §1, p. 1; Theorem 2, Proposition 3, Definitions 1–2 and Theorem 4, p. 2; Theorem 5, p. 3; proof of Theorem 1, pp. 3–4 (not read; unverified).
- For the Shestakov–Umirbaev degree estimate, see Karaś, Definitions 1–2, Theorem 4 and the remark after Theorem 4 (p. 2) on retaining conditions (i) and (iii) without (ii) of Definition 1 (not read; unverified). For the Poisson bracket degree formula and $\deg[F_1,F_2]\ge 2$, see p. 2 (not read; unverified). The applications to $(F_1,F_2)$ and $(F_1,F_3)$ are on pp. 3–4 (not read; unverified). The substitution bound used here is derived independently.
