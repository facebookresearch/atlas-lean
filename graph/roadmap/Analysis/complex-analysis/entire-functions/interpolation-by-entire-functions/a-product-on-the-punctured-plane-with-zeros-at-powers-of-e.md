# A product on the punctured plane with simple zeros at the powers of e

Put $q=e^{-1}$ and define

$$E(w)=\prod_{j=1}^{\infty}(1-q^j w),\qquad F(z)=(1-z)E(z)E(1/z)\quad(z\ne0).$$

Then $E$ is entire and $F$ is holomorphic on the punctured plane. The zeros of $F$ are exactly the points $e^n$ with $n\in\mathbb Z$, and each is simple.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Convergence of the infinite $q$-Pochhammer product](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/has-prod-q-pochhammer-inf.md): $E(w)=(qw;q)_\infty$.
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): a simple zero is a zero of multiplicity one; for $F$, take any value at $0$, which changes no multiplicity at a point $e^n$.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [A dominated series of holomorphic functions is holomorphic](../../cauchy-theory/holomorphic-sum-of-dominated-series.md)
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)

## Related topics

- [Convergence of the infinite $q$-Pochhammer product](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/has-prod-q-pochhammer-inf.md): $E(w)=(qw;q)_\infty$. That convergence statement is for fixed parameters.

## Expansion

A good expansion links:

- A page stating that, for $0<q<1$, the partial products of $\prod_{j\ge1}(1-q^jw)$ converge at every $w\in\mathbb C$ to an entire function whose zeros are exactly the points $q^{-j}$, $j\ge1$, each simple.
- A page stating the bound $|\operatorname{Log}(1-u)|\le2|u|$ for complex $|u|\le1/2$.
- A page stating that if $h$ is holomorphic near $z_0$ and $h(z_0)\ne0$, then $(z-z_0)h(z)$ has a zero of multiplicity one at $z_0$.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [A dominated series of holomorphic functions is holomorphic](../../cauchy-theory/holomorphic-sum-of-dominated-series.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=207), v1.10 (November 5, 2026), §8.2, for the problem this page answers: Exercise 8.2.11, p. 207, asks for an explicit function holomorphic on $\mathbb C\setminus\{0\}$ with simple zeros at the points $e^n$, $n\in\mathbb Z$. The product above is not in the exercise. The main result is derived here.
