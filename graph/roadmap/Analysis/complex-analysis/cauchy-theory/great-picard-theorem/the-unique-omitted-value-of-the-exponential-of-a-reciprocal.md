# The unique omitted value of the exponential of a reciprocal

Consider $F(z)=\exp(1/z)$ for $z\in\mathbb C\setminus\{0\}$. The origin is an essential isolated singularity. For every $r>0$,

$$F\bigl(\{z:0<|z|<r\}\bigr)=\mathbb C\setminus\{0\}.$$

In fact, each nonzero complex number is attained infinitely often in each of these punctured discs. Zero is not merely a value with finitely many preimages: it has none.

## Depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the exponential is the entire function given by its power series; in particular its value at zero is one.
- [Essential isolated singularity](is-essential-isolated-singularity-at.md): the function is holomorphic off the puncture, has no finite limit there, and its modulus does not tend to infinity.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the punctured disc is the open metric ball about zero with its center removed.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the exponential is entire and equals its derivative. For $H(w)=\exp(w)\exp(-w)$, split the difference quotient of the product into one increment of each factor. The two limits are $\exp(w)\exp(-w)$ and $-\exp(w)\exp(-w)$, so $H$ has zero derivative.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): at $z\ne0$ the difference quotient of the reciprocal is $-1/(z(z+h))$, tending to $-1/z^2$ as $h\to0$. Its composition with the exponential is therefore holomorphic on the punctured plane.
- [A function with zero derivative on a region is constant](../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): $H$ is constant on the connected plane and $H(0)=1$. Thus the exponential never vanishes, and zero is omitted by $F$.
- [Linear lower bound for the exponential](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/add-one-le-exp.md): at $z=1/n$, $F(z)=e^n\ge 1+n$. At $z=-1/n$, the product identity above gives $F(z)=1/e^n\to0$. These sequences exclude both a finite limit and a pole at zero.
- [Great Picard theorem](great-picard.md): at most one value can be taken only finitely often in some punctured disc about an essential singularity. Zero already uses up that exception, so every other value occurs infinitely often in every such disc.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=212), v4.5 (December 9, 2026), Appendix B, prose immediately before Theorem B.27, the theorem and the example immediately after it, printed p. 212. The prose states the infinite-occurrence form; the example specifies the essential singularity and the value never taken. See also Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=128), v1.10 (November 5, 2026), §5.2, example after Definition 5.2.6, printed p. 128, which exhibits the infinite principal part.
