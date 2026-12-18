# Testing interlacing by two compatible pairs

Let $f,g\in\mathbb R[x]$ be nonzero polynomials with nonnegative coefficients. Two polynomials $p,q$ are **compatible** if every combination $up+vq$ with real weights $u,v\ge 0$ has only real roots. The all-zero choice of weights imposes no condition; the choices with just one nonzero weight are included.

Write $d=\deg f$ and $e=\deg g$. Here **$f$ interlaces $g$** means that both polynomials are real-rooted, that $d\le e\le d+1$, and that their roots alternate in the following order. List the roots of $f$ as $r_1\ge\cdots\ge r_d$ and those of $g$ as $s_1\ge\cdots\ge s_e$, counting multiplicities. Require $s_i\ge r_i$ for $1\le i\le d$, and $r_i\ge s_{i+1}$ whenever $1\le i\le d$ and $i+1\le e$. These weak inequalities allow ties. In particular, at equal positive degrees the largest root of $g$ comes first.

Then $f$ interlaces $g$ **if and only if both $(f,g)$ and $(xf,g)$ are compatible**. The second test multiplies the first polynomial by $x$, not the second.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb R$, for the coefficient condition and the two weighted sums.
- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), applied to the complex roots of a real polynomial with multiplicity.
- [Real interlacing](../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/real-interlaces.md), for the case $e=d+1$. The convention in (2.4) of Savage–Visontai also permits $e=d$.

## Proof depends on

- Savage–Visontai, proof of Lemma 2.5 (arXiv v3, p. 6), use the compatibility criterion they cite from Chudnovsky–Seymour, 3.5: for real-rooted inputs with positive leading coefficients, their root counts on each closed ray $[t,\infty)$ differ by at most one if and only if the pair is compatible.
- For the extra zero of $xf$, use the multiset of roots of a product and the root of $x$ (Mathlib: `Polynomial.roots_mul`, `Polynomial.roots_X`). The proof of Lemma 2.5 counts this root on $[t,\infty)$ precisely for $t\le 0$.
- [Descartes' rule of signs with parity](../descartes-rule-of-signs/exists-sign-variations-eq-roots-count-p.md) gives the sign fact used on v3 p. 6: a nonzero polynomial with nonnegative coefficients has no positive root.
- [Compatibility by closed-ray root counts](compatibility-by-closed-ray-root-counts.md)
- [Directed interlacing by closed-ray root counts](directed-interlacing-by-closed-ray-root-counts.md)
- [Closed-ray root counts after multiplication by x](closed-ray-root-counts-after-multiplication-by-x.md)

## Related results

- [Common upper interlacing point](has-common-upper-interlacing.md) concerns the upper end of a family's root lists, rather than alternation along two whole lists.

## Sources

- D. G. Wagner's criterion as stated and proved in Carla D. Savage and Mirkó Visontai, [*The $s$-Eulerian polynomials have only real roots*](https://doi.org/10.1090/S0002-9947-2014-06256-9), *Transactions of the American Mathematical Society* **367** (2015), no. 2, 1441–1466. Locators refer to [arXiv:1208.3831v3](https://arxiv.org/pdf/1208.3831v3): §2.2, p. 4, for compatibility; §2.4, (2.4), p. 5, for root order; Lemma 2.5 and its proof, p. 6, for the equivalence and attribution.
