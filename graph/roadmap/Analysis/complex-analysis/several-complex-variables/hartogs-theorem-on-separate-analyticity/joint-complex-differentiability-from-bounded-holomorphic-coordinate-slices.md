# Local boundedness and holomorphy on coordinate slices imply joint holomorphy

Let $U\subseteq\mathbb C^n$ be open, $n\ge1$, and let $f:U\to\mathbb C$. Suppose that, when all but one coordinate are fixed, the resulting function of the remaining coordinate is holomorphic on the open slice where it is defined. Suppose also that every point of $U$ has a neighborhood in $U$ on which $|f|$ is bounded. Then $f$ has a complex Fréchet derivative at each point of $U$. No slice has to extend to an entire function, and joint continuity is not assumed.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): a local bound means one bound for all variables on a neighborhood, not a separate bound for each fixed choice of the other variables.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): on a coordinate slice the derivative is the ordinary complex derivative; the conclusion requires a single complex linear first-order approximation for simultaneous increments.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): fix $a\in U$. Choose a closed polydisc centered at $a$ of common radius $2r>0$ inside a neighborhood where $|f|\le M$. In each coordinate separately one-variable complex differentiability on an open neighborhood makes the slice analytic.
- [Taylor's theorem with Cauchy integral remainder](../../cauchy-theory/contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md): use the order-zero Cauchy formula on a coordinate circle of radius $2r$, keeping the other coordinates fixed. For points $u,v$ in the concentric disc of radius $r$, subtract the two kernels: their difference is $(u-v)/((\zeta-u)(\zeta-v))$. Both denominators have modulus at least $r$.
- [ML estimate for contour integrals](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the contour estimate on that circle bounds the change in the slice value by $2M|u-v|/r$. Change coordinates one at a time to obtain joint continuity on the closed polydisc of radius $r$. On its product of circles the boundary values are now continuous. Iterating the same one-variable Cauchy formula gives equation (1.1) for points inside, with kernel $\prod_j(\zeta_j-z_j)^{-1}$ and constant $(2\pi i)^{-n}$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): to read off the joint derivative, write $z=a+h$, $t_j=h_j/(\zeta_j-a_j)$ and $\eta=\max_j|h_j|/r$. For $\eta\le1/2$, $(1-t_j)^{-1}=1+t_j+t_j^2/(1-t_j)$, so the product of these $n$ factors is $1+\sum_j t_j+O_n(\eta^2)$ uniformly on the circles. Multiplying by the kernel at $a$ and integrating gives $f(a)$ plus a complex linear function of $h$. The integrated error is $O_n(M\eta^2)$: the kernel at $a$ has modulus $r^{-n}$ and the normalized contour lengths multiply to $r^n$. The error divided by $\|h\|$ tends to zero.

## Related topics

- [Osgood's lemma for functions bounded on open sets](differentiable-at-uncurry-of-separately-2.md): that two-block result allows a general normed space in the first variable but requires each slice to be differentiable on its entire ambient space. An arbitrary open coordinate slice need not have such an extension.
- [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md): that whole-space theorem assumes no local bound. The argument here starts from a local bound on the open domain.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=14), v4.5 (December 9, 2026), §1.1, Definition 1.1.2 and its footnote on p. 14; Proposition 1.1.3 and its proof via the iterated Cauchy formula (1.1), p. 15. The first-order kernel estimate above makes explicit the joint derivative. The assertion that local boundedness may be dropped is not used.
