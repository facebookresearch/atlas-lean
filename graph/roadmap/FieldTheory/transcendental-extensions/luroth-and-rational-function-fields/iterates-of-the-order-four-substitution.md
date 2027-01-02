# Iterates of the substitution x ↦ 1/(2 − 2x)

Let $K$ be a field of characteristic different from two, and let $\sigma$ be the substitution $x \mapsto 1/(2-2x)$ of the rational function field $K(x)$. Its iterates are

$$
\sigma(x) = \frac{1}{2-2x}, \qquad \sigma^2(x) = \frac{1-x}{1-2x}, \qquad \sigma^3(x) = \frac{2x-1}{2x}, \qquad \sigma^4(x) = x,
$$

so $\sigma$ has order four. With $D(x) = x(x-1)(x-\tfrac12)$ and $N(x) = x^4 - 3x^2 + 2x - \tfrac14$, the sum of the four iterates is

$$
x + \frac{1}{2-2x} + \frac{1-x}{1-2x} + \frac{2x-1}{2x} = \frac{N(x)}{D(x)},
$$

the polynomials $N$ and $D$ have no common root, and

$$
-\frac14\,(2-2x)^4\, D\!\left(\frac{1}{2-2x}\right) = D(x).
$$

## Depends on

- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md)

## Proof depends on

None.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288, read in [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2): Lemma 12 and the remark after it, which gives the four iterates and their sum (pp. 16–17). The identity for $D$ is the case of Lemma 12 obtained from the two polynomials $N$ and $N + D$ of degree four.
