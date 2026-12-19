# Two-shift summability of a bivariate partial fraction

Let $d\in\mathbb Q[x,y]$ be irreducible, let $j\ge1$ be an integer, and let $a\in\mathbb Q(x)[y]$ be nonzero with $\deg_y a<\deg_y d$. Consider the single partial-fraction term $f=a/d^j$ in $\mathbb Q(x,y)$.

Write $\sigma_x r(x,y)=r(x+1,y)$ and $\sigma_y r(x,y)=r(x,y+1)$. The forward differences are $\Delta_x r=\sigma_xr-r$ and $\Delta_y r=\sigma_yr-r$. Call $f$ **summable** if $f=\Delta_x g+\Delta_y h$ for some $g,h\in\mathbb Q(x,y)$; this is an identity of rational functions.

Then $f$ is summable if and only if both conditions hold:

1. There are integers $t\ne0$ and $\ell$ for which $d(x+t,y)=d(x,y+\ell)$.
2. Take the least positive $t$ admitting such a shift, with the corresponding $\ell$. There is a polynomial $p\in\mathbb Q(x)[y]$ with $\deg_y p<\deg_y d$ such that $a(x,y)=p(x+t,y-\ell)-p(x,y)$.

The first condition compares translates of the denominator polynomial itself. In the second, the shift in $y$ has the opposite sign and acts on the witness $p$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the numerator and its witness as polynomials in $y$ with coefficients in $\mathbb Q(x)$.
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for $\mathbb Q[x,y]$.
- [Fraction classes of an integral domain form a field](../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md), for $\mathbb Q(x)=\operatorname{Frac}(\mathbb Q[x])$ and $\mathbb Q(x,y)=\operatorname{Frac}(\mathbb Q[x,y])$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), for irreducibility of $d$ in $\mathbb Q[x,y]$.
- [Monoid action on a semiring by semiring endomorphisms](../difference-equations-in-sequences/monoid-actions-on-rings.md), here for the integer translations in the two independent variables.
- Hou–Wang, §2, Definition 2.1 (v1, p. 3), for equivalence under integer shifts; §3, (3.1)–(3.2) (pp. 6–7), for the partial fractions in $y$ over $\mathbb Q(x)$.

## Proof depends on

- Hou–Wang, Appendix, Lemma 4.5 (v1, pp. 15–16): a finite sum of $x$-translates provides the $x$-difference in the sufficiency argument; the remaining difference of $y$-translates telescopes in the $y$ direction.
- Gauss's lemma (`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`) carries the irreducibility of the primitive denominator $d$ from $\mathbb Q[x][y]$ to $\mathbb Q(x)[y]$, where Proposition 4.6 is applied.
- The polynomial-residue test, Proposition 4.6 (v1, p. 16), detects one-variable forward differences by vanishing of the residues at each shift orbit and multiplicity. Applied in the variable $y$ to (4.11), it supplies the orbit comparisons in Claims 1–2 (pp. 16–17).
- The residue comparisons for the least positive return shift, Table 1 (v1, p. 18), give the numerator equation and the strict bound on $\deg_y p$.

## Expansion

Formalize Theorem 3.3 for a single power of one irreducible denominator, preserving the least positive return shift in (3.4).

## Sources

- Qing-Hu Hou and Rong-Hua Wang, [*An algorithm for deciding the summability of bivariate rational functions*](https://doi.org/10.1016/j.aam.2014.11.002), *Advances in Applied Mathematics* **64** (2015), 31–49. Locators for [arXiv:1408.2473v1](https://arxiv.org/pdf/1408.2473v1): §3, (3.1)–(3.2), pp. 6–7; Theorem 3.3 and (3.3)–(3.4), p. 7; proof in the Appendix, pp. 15–18.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L257 "Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map"), for Gauss's lemma on primitive polynomials.
