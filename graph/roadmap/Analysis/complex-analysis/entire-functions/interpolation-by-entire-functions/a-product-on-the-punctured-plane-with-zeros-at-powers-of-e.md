# A product on the punctured plane with simple zeros at the powers of e

Put $q=e^{-1}$ and define

$$E(w)=\prod_{j=1}^{\infty}(1-q^j w),\qquad F(z)=(1-z)E(z)E(1/z)\quad(z\ne0).$$

Then $E$ is entire and $F$ is holomorphic on the punctured plane. The zeros of $F$ are exactly the points $e^n$ with $n\in\mathbb Z$, and each is simple.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md): the same entire function $E$ is evaluated at $z$ and at $1/z$; the latter evaluation requires $z\ne0$.
- [Multiplicity of a root of $f = w$](../tur-n-s-three-value-problem/root-mult.md): a simple zero means a zero of multiplicity one, or equivalently a vanishing value with nonzero first derivative.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): since $\operatorname{Log}(1)=0$ and $\operatorname{Log}'(1)=1$, choose $0<\delta<1$ so that $|\operatorname{Log}(1-u)|\le2|u|$ for $|u|<\delta$. On any disc $|w|<R$ choose $J$ with $q^J R<\delta$. Every factor with $j\ge J$ then lies in the right half-plane and has this logarithm.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md) and [A dominated series of holomorphic functions is holomorphic](../../cauchy-theory/holomorphic-sum-of-dominated-series.md): the tail logarithms are bounded by $2Rq^j$, a summable sequence. Their sum is holomorphic on the disc. Its exponential is nowhere zero and is the limit of the tail products, since each finite product is the exponential of its sum of logarithms. Multiplying by the first $J-1$ factors gives $E$ there. As $R$ is arbitrary, $E$ is entire. In each such disc only the finite factors can vanish. Their zeros $q^{-j}=e^j$ are distinct and simple.
- [Multiplicity of a root of $f = w$](../tur-n-s-three-value-problem/root-mult.md): $E(z)$ accounts for $e^j$ with $j\ge1$, while $E(1/z)$ accounts for $e^{-j}$ with $j\ge1$. Inversion has derivative $-1/z^2\ne0$ on the punctured plane, so the latter zeros are still simple. Neither family contains $1$, the simple zero of $1-z$. At every listed point exactly one factor vanishes, and away from the list none does.

## Related topics

- [Convergence of the infinite $q$-Pochhammer product](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/q-pochhammer-symbol/has-prod-q-pochhammer-inf.md): $E(w)=(qw;q)_\infty$. That convergence statement is for fixed parameters; the logarithm estimate above gives holomorphy in $w$ and identifies the zero orders.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=207), v1.10 (November 5, 2026), §8.2. The explicit construction is posed as an exercise in Exercise 8.2.11, p. 207. The formula above is a solution, not a formula printed in the exercise. Its tail estimate uses the logarithm argument of Proposition 8.1.3, p. 197, uniformly on each bounded disc.
