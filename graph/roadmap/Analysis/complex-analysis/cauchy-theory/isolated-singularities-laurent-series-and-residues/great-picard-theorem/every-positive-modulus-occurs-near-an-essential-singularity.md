# Every positive modulus occurs near an essential singularity

Let $U\subseteq\mathbb C$ be open, $p\in U$, and let $f:U\setminus\{p\}\to\mathbb C$ be holomorphic with an essential singularity at $p$. For every $r>0$ with $B(p,r)\subseteq U$, the set

$$\{\,|f(z)|:0<|z-p|<r\,\}$$

is either $(0,\infty)$ or $[0,\infty)$. The second alternative occurs exactly when $f$ has a zero in that punctured disc. Both alternatives are possible.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): $f$ is complex differentiable at every point of the open set $U\setminus\{p\}$.
- [Essential isolated singularity](is-essential-isolated-singularity-at.md): at the missing point there is neither a holomorphic filling nor a pole.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): the disc has positive radius and the center is not tested.
- [Modulus of a complex number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): the set records absolute values, not the complex values themselves.

## Proof depends on

- [Casorati–Weierstrass theorem](../casorati-weierstrass.md): fix a punctured disc and a target modulus $s>0$. Its image is dense in the complex plane, so it meets both open sets $\{|w|<s\}$ and $\{|w|>s\}$. Choose preimages $z_-$ and $z_+$ in that same punctured disc.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): join $z_-$ to $z_+$ inside the punctured disc, for instance by radial segments and a circular arc about $p$ at a common positive radius less than $r$. Along this path the continuous real function $|f|$ crosses $s$. This proves actual attainment of each positive modulus, not just density. No negative value is possible, so only membership of zero remains to decide.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): for examples take $E(z)=\exp(1/z)$ and $E(z)-1$ at $p=0$. Both are holomorphic off zero. Along $z=1/k$ and $z=-1/k$ the values of $E$ tend respectively to infinity and to zero; subtracting one retains an unbounded sequence and a finite limiting value. Thus both singularities are essential. The exponential never vanishes, since $e^we^{-w}=1$, so the modulus range for $E$ excludes zero. For $E-1$ the points $z=(2\pi i k)^{-1}$, $k=1,2,\ldots$, are zeros tending to the puncture, giving the closed-endpoint range in every punctured disc.

## Related topics

- [Great Picard theorem](great-picard.md): the great Picard theorem controls individual complex values. For the modulus conclusion alone, density and continuity along paths suffice.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=130), v1.10 (November 5, 2026), §5.2. The range and the request for both examples are posed as an exercise in Exercise 5.2.23(a)–(b), printed p. 130. Theorem 5.2.7, p. 129, gives density on punctured discs. The example following Definition 5.2.6, p. 128, treats $e^{1/z}$; §1.2.4, pp. 17–18, gives nonvanishing and periodicity of the exponential.
