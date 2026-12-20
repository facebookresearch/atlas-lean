# A polynomial sequence converging pointwise to the floor of the real part

There is a sequence of complex polynomials $P_n$ such that, for every $z\in\mathbb C$,

$$\lim_{n\to\infty} P_n(z)=\lfloor\operatorname{Re}z\rfloor.$$

Here $\lfloor x\rfloor$ is the integer $k$ with $k\le x<k+1$. In particular the limit on the whole vertical line $\operatorname{Re}z=k$ is $k$, not $k-1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the approximants are polynomials in $z$ with complex coefficients. The convergence is tested at each fixed $z$, not uniformly on the plane.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): for $n\ge2$ and integers $-n\le k\le n$, take the closed rectangles $R_{n,k}=\{x+iy:k\le x\le k+1-1/n,\ |y|\le n\}$. Their union $K_n$ is compact. Its complement is connected: a point at height $|y|\le n$ outside the rectangles lies in a vertical gap or beyond the outermost rectangle, and can move straight above them. Points below all the rectangles can go around their ends to the same upper region.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): take disjoint open neighborhoods of the finitely many rectangles, on each of which the function to be approximated is the constant $k$, and measure the error of $P_n$ by its supremum over each $R_{n,k}$. For a fixed $z=x+iy$, put $k=\lfloor x\rfloor$. Eventually $n\ge\max(|k|,|y|)$ and $1/n<k+1-x$, so $z\in R_{n,k}$ and $P_n(z)\to k$. Keeping each left edge in its rectangle is what gives the correct value at integer real parts.
- [Polynomial approximation on a compact set with connected complement](../meromorphic-functions-on-the-riemann-sphere/rational-approximation-with-prescribed-poles/polynomial-approximation-with-connected-complement.md): the function equal to $k$ near each $R_{n,k}$ is holomorphic on a neighborhood of $K_n$, whose complement is connected, so one polynomial $P_n$ satisfies $|P_n(z)-k|<1/n$ on every $R_{n,k}$.

## Related topics

- [Montel's theorem](montel.md): another theorem about sequences of holomorphic functions on plane domains.
- [Runge's theorem](../../../approximation-theory/runge.md): this rational approximation statement allows a denominator that does not vanish on the compact set. The construction needs polynomial approximants.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=214), v1.10 (November 5, 2026), §9.2. The existence statement is posed as an exercise in Exercise 9.2.6, printed p. 214. The rectangles above adapt the separated compact sets in Example 9.2.4, pp. 212–213; the approximation input is Theorem 9.2.3, p. 212.
