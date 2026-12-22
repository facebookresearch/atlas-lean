# Taylor coefficient bounds transfer to the relative holomorphic hull

Let $U\subsetneq\mathbb C^n$ be a domain, $K\subset U$ nonempty and relatively compact, and $f:U\to\mathbb C$ holomorphic. Put $D_r=\{v: |v_j|<r_j\text{ for every }j\}$, with $r_j>0$. Suppose the union $K+D_r$ of the translates $q+D_r$ for $q\in K$ has compact closure in $U$, and let $M>0$ bound $|f|$ there.

Take $p$ in the relative holomorphic hull of $K$ in $U$: for each holomorphic $h:U\to\mathbb C$ one has $|h(p)|\le\sup_{q\in K}|h(q)|$. For every multi-index $\alpha\in\mathbb N_0^n$, the Taylor coefficient at $p$ satisfies

$$\left|\frac{\partial^\alpha f(p)}{\alpha!}\right|\le \frac{M}{r^\alpha},\qquad \alpha!=\prod_j\alpha_j!,\quad r^\alpha=\prod_j r_j^{\alpha_j}.$$

Consequently the Taylor series of $f$ at $p$ defines a holomorphic function on all of $p+D_r$ and agrees with $f$ near $p$. The hypothesis concerns translates about $K$; it does not require $p+D_r\subset U$.

## Depends on

- [Taylor Coeff](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-coeff.md): translate the center to the origin; each component of the multi-index counts the derivatives in that coordinate.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the open polydisc is a product of open complex discs with the indicated radii.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): relative compactness refers to the closure in the ambient complex space being compact and contained in the domain.
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): membership in the relative hull compares the modulus of each holomorphic test at the point with its supremum on the original set.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): all the holomorphic test functions are complex differentiable on the open domain.

## Proof depends on

- [Holomorphic functions of several variables are smooth](../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md): each mixed holomorphic partial of $f$ is holomorphic on $U$. Test the hull with this derivative: its bound on the centers $q\in K$ is therefore also a bound at $p$.
- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): on a smaller closed polydisc with radii $s_j<r_j$, the absolute value of the $\alpha$ term is at most $M\prod_j(s_j/r_j)^{\alpha_j}$. Summing the finite rectangular majorants factors them into one geometric sum in each coordinate, hence bounds the full nonnegative sum.
- [Weierstrass M-test: normal convergence implies uniform convergence](../convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): sum the Taylor polynomials by total degree. The geometric majorant gives uniform convergence on each smaller closed polydisc.
- [Weierstrass convergence theorem in several variables](../../complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): the locally uniform sum of the polynomial partial sums is holomorphic throughout the translated open polydisc.
- [Analytic At of differentiable On of mem nhds](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): the original function is analytic in a neighborhood of the hull point.
- [Eventually has Sum taylor Coeff](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): after translation, the Taylor expansion of the original function already agrees with it near the center; no claim of agreement on every other component of the overlap is needed.

## Expansion

Attach the sharp multi-index Cauchy estimate of Proposition 1.2.2 (p. 22) at each $q\in K$, with bound $M/r^\alpha$ for the normalized coefficient on the polydisc of polyradius $r$.

## Related topics

- [Cauchy estimates on a polydisc, for mixed derivatives](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-le-of-polydis.md): the mixed Fréchet estimate has an order-dependent loss and assumes a closed polydisc about the evaluation point is in the domain. That is not the transfer estimate above.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=100), v4.5 (December 9, 2026), §2.6, proof of Theorem 2.6.3, implication (i) ⇒ (ii), printed pp. 100–101, from the bound on the union of translates through local agreement of the Taylor sum. See [Definition 2.6.1, p. 98](https://www.jirka.org/scv/scv.pdf#page=98), and [Proposition 1.2.2, p. 22](https://www.jirka.org/scv/scv.pdf#page=22), for the relative hull and the coefficient estimate.
