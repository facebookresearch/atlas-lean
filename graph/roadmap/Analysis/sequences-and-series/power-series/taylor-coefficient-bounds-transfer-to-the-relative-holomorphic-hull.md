# Taylor coefficient bounds transfer to the relative holomorphic hull

Let $U\subsetneq\mathbb C^n$ be a domain, $K\subset U$ nonempty and relatively compact, and $f:U\to\mathbb C$ holomorphic. Put $D_r=\{v: |v_j|<r_j\text{ for every }j\}$, with $r_j>0$. Suppose the union $K+D_r$ of the translates $q+D_r$ for $q\in K$ has compact closure in $U$, and let $M>0$ bound $|f|$ there.

Take $p$ in the relative holomorphic hull of $K$ in $U$: for each holomorphic $h:U\to\mathbb C$ one has $|h(p)|\le\sup_{q\in K}|h(q)|$. For every multi-index $\alpha\in\mathbb N_0^n$, the Taylor coefficient at $p$ satisfies

$$\left|\frac{\partial^\alpha f(p)}{\alpha!}\right|\le \frac{M}{r^\alpha},\qquad \alpha!=\prod_j\alpha_j!,\quad r^\alpha=\prod_j r_j^{\alpha_j}.$$

Consequently the Taylor series of $f$ at $p$ defines a holomorphic function on all of $p+D_r$ and agrees with $f$ near $p$. The hypothesis concerns translates about $K$; it does not require $p+D_r\subset U$.

## Depends on

- [Taylor Coeff](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-coeff.md)
- [Taylor Series](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-series.md)
- [Polyradius Weight](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/polyradius-weight.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Holomorphic functions of several variables are smooth](../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md)
- [Analytic At of differentiable On of mem nhds](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md)
- [Iterated Fréchet derivatives of an analytic map are analytic](iterated-derivatives-of-an-analytic-map.md)
- [Joint analyticity of multilinear evaluation](multilinear-evaluation.md)
- [Substitution preserves local analyticity](../../calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md)
- [A function analytic at each point of a set is differentiable on it](../../calculus-in-normed-spaces/smooth-maps/analytic-on-nhd-differentiable-on.md)
- [Iterated FDeriv comp add continuous Linear Map](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/iterated-fderiv-comp-add-continuous-line.md)
- [The iterated derivative as a sum over permutations](symmetrising-a-multilinear-coefficient.md)
- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [The geometric series on the unit polydisc](the-geometric-series-on-the-unit-polydisc.md)
- [The Weierstrass bound for an indexed family](../convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Weierstrass convergence theorem in several variables](../../complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md)
- [Eventually has Sum taylor Coeff](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md)

## Expansion

The sharp multi-index Cauchy estimate at the center of a polydisc (Proposition 1.2.2, p. 22): $|\partial^\alpha f(q)/\alpha!|\le M/r^\alpha$ for every $q\in K$ and every multi-index $\alpha$.

## Related topics

- [Cauchy estimates on a polydisc, for mixed derivatives](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-le-of-polydis.md): the mixed Fréchet estimate has an order-dependent loss and assumes a closed polydisc about the evaluation point is in the domain. That is not the transfer estimate above.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=100), v4.5 (December 9, 2026), §2.6, proof of Theorem 2.6.3, implication (i) ⇒ (ii), printed pp. 100–101, from the bound on the union of translates through local agreement of the Taylor sum. See [Definition 2.6.1, p. 98](https://www.jirka.org/scv/scv.pdf#page=98), and [Proposition 1.2.2, p. 22](https://www.jirka.org/scv/scv.pdf#page=22), for the relative hull and the coefficient estimate.
