# Isolation intervals for the three real roots of a monic cubic

Let $P(x)=x^3+ax^2+bx+c$ have real coefficients with $b<a^2/3$. Set

$$
\phi=-\frac{a}{3},\qquad r=\frac{\sqrt{a^2-3b}}{3},\qquad
c_0=\frac{ab}{3}-\frac{2a^3}{27},\qquad c_2=c_0-2r^3,\quad c_1=c_0+2r^3.
$$

Suppose $c_2\le c\le c_1$. The three roots of $P$, counted with multiplicity, are real. Write them in increasing order as $x_3\le x_2\le x_1$. At least two are distinct, and $x_1-x_3\le 2\sqrt{3}\,r$. The following closed intervals locate each root:

| Constant term | Smallest root $x_3$ | Middle root $x_2$ | Largest root $x_1$ |
|---|---|---|---|
| $c_2\le c\le c_0$ | $[\phi-\sqrt{3}\,r,\phi-r]$ | $[\phi-r,\phi]$ | $[\phi+\sqrt{3}\,r,\phi+2r]$ |
| $c_0\le c\le c_1$ | $[\phi-2r,\phi-\sqrt{3}\,r]$ | $[\phi,\phi+r]$ | $[\phi+r,\phi+\sqrt{3}\,r]$ |

At $c=c_2$, the two smaller roots coincide at $\phi-r$ and the simple root is $\phi+2r$. At $c=c_1$, the two larger roots coincide at $\phi+r$ and the simple root is $\phi-2r$. Both rows apply at $c=c_0$, where the roots are $\phi-\sqrt{3}\,r$, $\phi$, and $\phi+\sqrt{3}\,r$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with real coefficients and leading coefficient one.
- [Real-rooted polynomials](../real-rooted-polynomials/is-real-rooted.md), for the condition on the multiset of roots.

## Proof depends on

- Prodanov, Lemma 2 (arXiv v2, pp. 3–4), for the real-root criterion obtained by treating the cubic discriminant as a quadratic in $c$.
- [Derivative of a cubic polynomial](../../../Analysis/numerical-analysis/interpolation-and-quadrature/polynomial-and-spline-interpolation/hermite-cubic/deriv-cubic.md) and [Double root criterion in divisibility form](../taylor-expansion-and-double-roots/sq-dvd-iff-eval-and-derivative-eval-eq-z.md), for the double roots of the two endpoint cubics.
- [Coefficients of a product of affine linear polynomials](../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md), applied to the quadratic coefficient of the product of the three monic linear factors. This gives the sum of roots used to locate the simple root at each endpoint (Prodanov, v2, pp. 5–6).
- The equilateral-triangle construction recalled by Prodanov (v2, §2, pp. 2–3) realizes the ordered roots as projections of the vertices. Lemma 3 (pp. 4–5) bounds their separation by the side length; the proof of Theorem 1 compares the projections with those for the balanced cubic and the two endpoint cubics.

## Expansion

Formalize the two sets of interval inclusions in Prodanov's Theorem 1 (v2, pp. 5–6) using the thresholds in equations (4)–(5), p. 3. Retain multiplicities at the two extreme constant terms and the common boundary $c=c_0$.

## Sources

- Emil M. Prodanov, [*The Siebeck–Marden–Northshield Theorem and the Real Roots of the Symbolic Cubic Equation*](https://doi.org/10.1007/s00025-022-01667-8), *Results in Mathematics* **77** (2022), Article 126. Read in the author's [arXiv:2107.01847v2](https://arxiv.org/pdf/2107.01847v2): equations (4)–(5) on p. 3 give the thresholds; Theorem 1 on p. 5 gives the isolation intervals and the separation bound, with proof on pp. 5–6.
