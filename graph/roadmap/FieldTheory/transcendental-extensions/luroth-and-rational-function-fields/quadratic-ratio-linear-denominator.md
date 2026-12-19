# Reduction to a linear denominator outside the characteristic-two square case

**Lemma.** Let $K$ be a field and $x$ an indeterminate. Let $g$ and $h$ be [polynomials over $K$](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with no common factor of positive degree, with $h\ne 0$ and $\max\{\deg g,\deg h\}=2$. Put $R=g/h$ in the [rational function field](../exists-alg-equiv-apply-x-eq-moebius.md) $K(x)$. Assume that $K$ has [characteristic](../../extensions-and-closure/field-theory-reading-route.md#prerequisites) different from two or that at least one of $g$ and $h$ has a nonzero coefficient of $x$.

There are input and output substitutions $S$ and $T$ such that $T\circ R\circ S=p/q$ for polynomials $p,q\in K[x]$ with no common factor of positive degree, $\deg p=2$, and $\deg q=1$. The input substitution can be chosen as $S=U\circ V$, where $U$ is the identity or $x\mapsto x+1$, and $V$ is the identity or $x\mapsto 1/x$. The output substitution can be chosen as the identity or $y\mapsto 1/(y-b)$ for some $b\in K$, where $y$ denotes the output variable.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md)
- [Field theory reading route](../../extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**.

## Proof depends on

- [Two coefficient identities force vanishing linear terms](vanishing-quadratic-coefficient-cross-products.md)
- [The polynomial shift is the Taylor shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md)

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288. [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2#page=4), §2, proof of Theorem 2, pp. 4–5, from the translation by $1$ through the construction of a denominator of degree one.
