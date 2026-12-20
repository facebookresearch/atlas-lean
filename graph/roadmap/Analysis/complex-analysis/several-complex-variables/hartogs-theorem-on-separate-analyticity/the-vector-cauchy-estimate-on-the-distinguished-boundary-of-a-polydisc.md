# The vector Cauchy estimate on the distinguished boundary of a polydisc

Let $a\in\mathbb C^n$, let $r_1,\ldots,r_n>0$, and let $D$ be the product of the open discs $|z_j-a_j|<r_j$. Its distinguished boundary is the torus $T$ on which $|z_j-a_j|=r_j$ for every $j$. Suppose $f:\overline D\to\mathbb C^m$ is continuous on the closed polydisc and holomorphic in $D$. For every multi-index $\alpha\in\mathbb N_0^n$,

$$\|\partial^\alpha f(a)\|_2\le \frac{\alpha!}{r^\alpha}\sup_{\zeta\in T}\|f(\zeta)\|_2,\qquad \alpha!=\prod_j\alpha_j!,\quad r^\alpha=\prod_jr_j^{\alpha_j}.$$

Here $\partial^\alpha$ takes $\alpha_j$ complex derivatives in coordinate $j$, component by component. The right-hand side uses one supremum of the vector norm, not a sum of separate component suprema. No holomorphic continuation across $T$ is required.

## Depends on

- [A polydisc with permitted whole-plane factors](../wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md): $D=\Delta_r(a)$ with all radii finite.
- [Taylor Coeff](../rings-of-convergent-power-series/taylor-coeff.md): after translating the center to zero, the multi-index specifies the coefficient for each scalar component of the Taylor series.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each factor of the polydisc is an open complex ball; the distinguished boundary requires equality in every coordinate.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm in the estimate is the Euclidean norm on the complex target.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy and the mixed coordinate derivatives are taken on the open polydisc.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): fix $0<t<1$ and use circles of radii $t r_j$. Apply the one-variable Cauchy coefficient formula in each coordinate, keeping the others in the open polydisc. Extracting order $\alpha_j$ in each variable gives $\partial^\alpha f(a)/\alpha!$. The vector integral is computed componentwise.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the inner tori are compactly inside $D$. In angular coordinates the iterated coefficients become a single integral on $[0,2\pi]^n$ with normalized product measure: the integrand is $f(a+(t r_j e^{i\theta_j})_j)e^{-i\sum_j\alpha_j\theta_j}/\prod_j(t r_j)^{\alpha_j}$. On the compact cube it is continuous and integrable.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): let $t$ increase to one. Continuity on $\overline D$ gives a uniform bound for the numerator and pointwise convergence to the boundary integrand. For $t\ge1/2$ the denominator is bounded away from zero. The resulting integral over the boundary angles still equals $\partial^\alpha f(a)/\alpha!$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): take the Euclidean norm of the vector integral before estimating it. The phase has modulus one and normalized angular measure has mass one, giving the stated factor $r^{-\alpha}$ for the coefficient.

## Related topics

- [Cauchy estimates on a polydisc, for mixed derivatives](../holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-le-of-polydis.md): the multilinear bound allows arbitrary derivative directions and Banach targets, but uses a bound on the closed polydisc, holomorphy past it and a total-order constant; it is not this sharp multi-index estimate.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=38), v4.5 (December 9, 2026), §1.5, proof of Theorem 1.5.1, pp. 37–38. The vector estimate used on p. 38 is posed as an exercise in Exercise 1.5.2 on that page. For the mixed scalar coefficient formula see §1.2, Proposition 1.2.2 and proof, pp. 22–23.
