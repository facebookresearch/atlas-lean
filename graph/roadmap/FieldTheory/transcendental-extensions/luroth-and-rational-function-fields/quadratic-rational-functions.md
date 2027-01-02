# Normal forms for quadratic rational functions

Let $K$ be a field and $x$ an indeterminate. Consider $R(x)=g(x)/h(x)$ in $K(x)$, where $g,h\in K[x]$ have no common factor of positive degree, $h\ne0$, and $\max\{\deg g,\deg h\}=2$.

There exist two independently chosen changes of variable $S$ and $T$, each a finite composition of maps of the forms

$$x\longmapsto ax+b\quad(a\in K^\times,\ b\in K),\qquad x\longmapsto 1/x,$$

such that the transformed rational function $T\circ R\circ S$ has one of the following forms:

- If $K$ has characteristic different from two, the form is $x+\sigma/x$ for some $\sigma\in K^\times$.
- If $K$ has characteristic two, the form is either $x+\sigma/x$ for some $\sigma\in K^\times$ or $x^2$.

These are identities of rational functions. The change at the output need not be the inverse of the change at the input, and the statement does not specify a unique $\sigma$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with coefficients in $K$.
- [The extension degree given by a reduced rational function](extension-degree.md), for the degree convention using the larger degree in a reduced numerator and denominator.
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md), for affine changes and inversion as invertible fractional linear substitutions over $K$.
- [Field theory reading route](../../extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for the characteristic of a field.

## Proof depends on

- [The polynomial shift is the Taylor shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md), for the effect of translation on the quadratic and linear coefficients.
- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), in $K[x]$, to rule out a common zero of the reduced numerator and denominator.
- [Quadratic ratios without linear terms reduce to the square map in characteristic two](quadratic-ratio-square-map.md)
- [Reduction to a linear denominator outside the characteristic-two square case](quadratic-ratio-linear-denominator.md)
- [Normalizing a quadratic numerator over a linear denominator](normalize-quadratic-over-linear.md)

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288, Theorem 2. In [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2), the statement is on p. 4 and the proof spans pp. 4–5.
