# A pole becomes a reciprocal power in a local coordinate

Let $f$ be holomorphic on a punctured disc about $p\in\mathbb C$ and have a pole of order $k\ge1$ at $p$. Thus $|f(z)|\to\infty$ as $z\to p$, and $k$ is the least positive integer for which $(z-p)^k f(z)$ is bounded near $p$. There is a holomorphic coordinate $g$ on a neighborhood $V$ of $p$, with $g(p)=0$ and $g'(p)\ne0$, such that

$$f(z)=\frac{1}{g(z)^k}\qquad (z\in V\setminus\{p\}).$$

Here $g$ is a biholomorphism from $V$ onto its image. There is no value of $f$ to specify at $p$; the coordinate, not the function with the pole, extends across the center.

## Depends on

- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md): a nonzero derivative at the center makes the new holomorphic parameter a local coordinate.
- [Biholomorphic maps between open sets of the plane](../../geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md): on the chosen neighborhood the coordinate map is bijective onto its open image and has a holomorphic inverse.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the original punctured disc is an open Euclidean ball with its center removed.

## Proof depends on

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../isolated-singularities/riemann-removable-singularity.md): shrink the disc so that $|f|>1$ on the punctured disc. Its reciprocal is holomorphic and bounded there and tends to zero at $p$. Extend the reciprocal to a holomorphic $h$ with $h(p)=0$. It is not identically zero on any neighborhood of $p$, since it is nonzero off the center.
- [Analytic At of differentiable On of mem nhds](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): the extended reciprocal is analytic at the center.
- [Local normal form, nonconstant case](exists-eq-add-pow.md): apply the local normal form to $h$. Since $h(p)=0$, this gives $h=g^m$ for some $m\ge1$, with $g(p)=0$, $g$ holomorphic and injective nearby, and $g^{\prime}(p)\ne0$. Now $g(z)/(z-p)\to g^{\prime}(p)$, so its modulus is bounded above and bounded away from zero on a smaller punctured disc. Thus $|(z-p)^j f(z)|=|z-p|^{j-m}|(z-p)/g(z)|^m$ is bounded exactly for integers $j\ge m$. The least positive such exponent is $k$, so $m=k$.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): the real differential of $g$ at $p$ is multiplication by its nonzero complex derivative. After shrinking, the real inverse is smooth and its differential is the inverse of a complex-linear isomorphism at each point. The inverse is therefore holomorphic.

## Related topics

- [Local normal form at a zero, meromorphic order](exists-eq-pow-of-meromorphic-order-at-eq.md): this form starts with a function analytic and zero at the center. It applies to the extended reciprocal, not directly to the function with the pole.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=127), v1.10 (November 5, 2026), §5.2: this pole coordinate is posed as an exercise in Exercise 5.2.9, p. 127. The proved inputs are Corollary 5.2.3 and the explanation after Definition 5.2.4, p. 126 (the extended reciprocal has a zero of the same order), and Theorem 5.1.3, p. 123 (a local power coordinate at a zero).
