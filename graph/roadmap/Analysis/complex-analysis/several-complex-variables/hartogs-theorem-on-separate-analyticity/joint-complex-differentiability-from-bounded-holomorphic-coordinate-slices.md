# Local boundedness and holomorphy on coordinate slices imply real smoothness

Let $U\subseteq\mathbb C^n$ be open, $n\ge1$, and let $f:U\to\mathbb C$. Suppose that, when all but one coordinate are fixed, the resulting function of the remaining coordinate is holomorphic on the open slice where it is defined. Suppose also that every point of $U$ has a neighborhood in $U$ on which $|f|$ is bounded. Then $f$ is continuous on $U$ and, with $\mathbb C^n$ viewed as $\mathbb R^{2n}$, infinitely differentiable in the real sense on $U$. Moreover, for each $k$ the partial derivative $\partial f/\partial z_k$, the complex derivative of the slice in $z_k$, again satisfies both hypotheses: it is bounded on a neighborhood of each point of $U$ and holomorphic on each open coordinate slice. No slice has to extend to an entire function, and joint continuity is not assumed.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): a local bound means one bound for all variables on a neighborhood, not a separate bound for each fixed choice of the other variables.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy of a one-variable slice on its open slice, and its complex derivative.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): infinite real differentiability, order $\infty$ over $\mathbb R$ on the open set $U$.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): fix $a\in U$. Choose a closed polydisc centered at $a$ of common radius $2r>0$ inside a neighborhood where $|f|\le M$. In each coordinate separately one-variable complex differentiability on an open neighborhood makes the slice analytic.
- [Taylor's theorem with Cauchy integral remainder](../../cauchy-theory/contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md): use the order-zero Cauchy formula on a coordinate circle of radius $2r$, keeping the other coordinates fixed. For points $u,v$ in the concentric disc of radius $r$, subtract the two kernels: their difference is $(u-v)/((\zeta-u)(\zeta-v))$. Both denominators have modulus at least $r$.
- [ML estimate for contour integrals](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the contour estimate on that circle bounds the change in the slice value by $2M|u-v|/r$. Change coordinates one at a time to obtain joint continuity on the closed polydisc of radius $r$. On its product of circles the boundary values are now continuous. Iterating the same one-variable Cauchy formula gives equation (1.1) for points inside, with kernel $\prod_j(\zeta_j-z_j)^{-1}$ and constant $(2\pi i)^{-n}$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): in (1.1) the boundary values are continuous and bounded by $M$, and for $z$ in a smaller concentric polydisc every real partial derivative of the kernel in $z$ is bounded on the product of circles. Differentiating under the integral sign to every order gives real smoothness near $a$. The integral with the kernel differentiated in $z_k$ gives $\partial f/\partial z_k$; it is bounded near $a$ and holomorphic in each variable separately.

## Related topics

- [Osgood's lemma for functions bounded on open sets](differentiable-at-uncurry-of-separately-2.md): that two-block result allows a general normed space in the first variable and concludes joint complex differentiability, but requires each slice to be differentiable on its entire ambient space. An arbitrary open coordinate slice need not have such an extension.
- [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md): that whole-space theorem assumes no local bound and concludes joint complex differentiability. The statement here assumes a local bound on an open domain and concludes real smoothness.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=14), v4.5 (December 9, 2026), §1.1, Definition 1.1.2 and its footnote on p. 14; Proposition 1.1.3, p. 15, for the conclusion, and its proof via the iterated Cauchy formula (1.1), p. 15. The assertion that local boundedness may be dropped is not used.
