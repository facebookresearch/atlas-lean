# The integral cohomology ring of finite complex projective space

For each $n\geq 0$, the graded integral cohomology ring of $\mathbb{CP}^n$
is

$$
H^*(\mathbb{CP}^n;\mathbb Z)\cong\mathbb Z[x]/(x^{n+1}),\qquad |x|=2.
$$

For $n\geq 1$, normalize $x$ so that it evaluates to $1$ on the
complex-oriented projective line $\mathbb{CP}^1\subset\mathbb{CP}^n$.
For $n=0$ the quotient sets $x=0$. The usual linear inclusion of
projective spaces pulls back the normalized generator to the normalized
generator (or to zero when the smaller space is a point).

## Depends on

- [The cup product](cup-product.md)

## Proof depends on

- [Cellular homology](cellular-homology.md)
- [Poincaré duality for closed manifolds](../orientation-duality/poincare-duality-theorem.md), when using the coordinate hyperplanes to identify the powers.

## Expansion

Use the CW structure with one cell in each even degree. The groups alone
do not determine the ring: prove that powers of the normalized class are
generators, for example by using cap product duality and the coordinate
hyperplanes. Show that the chosen orientation of the projective line fixes
the generator and that restriction to each smaller projective space
preserves it.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, 2015 reprinting, §3.2, “Spaces with Polynomial Cohomology,” Theorem 3.19 (originally numbered Theorem 3.12), and §3.3, Example 3.40.
