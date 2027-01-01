# Quadratic ratios without linear terms reduce to the square map in characteristic two

**Lemma.** Let $K$ be a field of [characteristic two](../../extensions-and-closure/field-theory-reading-route.md#prerequisites) and $x$ an indeterminate. Let $g(x)=g_2x^2+g_0$ and $h(x)=h_2x^2+h_0$ be [polynomials over $K$](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with no common factor of positive degree, with $h\ne 0$ and $\max\{\deg g,\deg h\}=2$. Put $R=g/h$ in the [rational function field](../exists-alg-equiv-apply-x-eq-moebius.md) $K(x)$.

If $h_2=0$, an affine change at the output takes $R$ to $x^2$. If $h_2\ne 0$, the output substitution $y\mapsto 1/(y-g_2/h_2)$ followed by an affine change takes $R$ to $x^2$. Here $y$ denotes the output variable, and an affine change is a map $y\mapsto ay+b$ with $a,b\in K$ and $a\ne 0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md)
- [Field theory reading route](../../extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**.

## Proof depends on

None.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288. [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2#page=4), §2, proof of Theorem 2, p. 4, characteristic-two subcases $h_2=0$ and $h_2\ne 0$.
