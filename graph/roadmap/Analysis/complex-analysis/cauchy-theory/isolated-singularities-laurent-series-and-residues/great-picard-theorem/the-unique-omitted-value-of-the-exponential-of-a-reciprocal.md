# The unique omitted value of the exponential of a reciprocal

Consider $F(z)=\exp(1/z)$ for $z\in\mathbb C\setminus\{0\}$. The origin is an essential isolated singularity. For every $r>0$,

$$F\bigl(\{z:0<|z|<r\}\bigr)=\mathbb C\setminus\{0\}.$$

In fact, each nonzero complex number is attained infinitely often in each of these punctured discs. Zero is not merely a value with finitely many preimages: it has none.

## Depends on

- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the exponential is the entire function given by its power series; in particular its value at zero is one.
- [Essential isolated singularity](is-essential-isolated-singularity-at.md): the function is holomorphic off the puncture, has no finite limit there, and its modulus does not tend to infinity.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): the punctured disc is the open metric ball about zero with its center removed.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the product of the exponentials at opposite arguments.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): establish holomorphy of the reciprocal exponential away from the origin.
- [A function with zero derivative on a region is constant](../../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): use constancy of the product to rule out zeros of the exponential.
- [Linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): distinguish the limits along the two real rays to identify the essential singularity.
- [Great Picard theorem](great-picard.md): obtain infinite attainment of each nonzero value in every punctured disc.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=212), v4.5 (December 9, 2026), Appendix B, prose immediately before Theorem B.27, the theorem and the example immediately after it, printed p. 212. The prose states the infinite-occurrence form; the example specifies the essential singularity and the value never taken. See also Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=128), v1.10 (November 5, 2026), §5.2, example after Definition 5.2.6, printed p. 128, which exhibits the infinite principal part.
