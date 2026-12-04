# Split-sample pricing attains monopoly profit

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md) with purchases of $0$ or $1/n$ units and valuations drawn independently from an unknown $F$, partition the buyers into two equal halves $S_1, S_2$ and offer every buyer of each half $S$ the price $p_S$, a maximizer, assumed here to exist, of

$$p \mapsto p\,(1 - \hat F(p \mid v_{N \setminus S})) - C(1 - \hat F(p \mid v_{N \setminus S})),$$

computed from the other half's valuations, where $\hat F(\cdot \mid v_{N \setminus S})$ is a distribution function. If $\sup_v |\hat F(v \mid v_{N \setminus S}) - F(v)| \to 0$ in probability as $n \to \infty$, assumed here, the cost function $C : [0, 1] \to \mathbb{R}$ is continuous, and the asymptotically optimal posted price $p^*$, maximizing $p\,(1 - F(p)) - C(1 - F(p))$, is unique, the prices converge to $p^*$ in probability and the expected profit converges to $\pi^*$. This mechanism satisfies (M) even when estimated virtual valuations would not, but ignores half of the buyers' information in setting each price.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)
- [Posted pricing is asymptotically optimal with known demand](posted-pricing-is-asymptotically-optimal-with-known-demand.md)

## Proof depends on

- [Berge's maximum theorem: upper hemicontinuity of the maximizers](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-upper-hemicontinuous-argma.md)
None.

## Expansion

The source invokes the theorem of the maximum. A good expansion proves convergence of the maximizers to the unique $p^*$ from uniform convergence of the objective, which needs $C$ continuous, and derives the convergence of expected profit, including the quantity sold to each half.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section IV, the paragraph on nonparametric estimation after Proposition 7 (pp. 521–522).
