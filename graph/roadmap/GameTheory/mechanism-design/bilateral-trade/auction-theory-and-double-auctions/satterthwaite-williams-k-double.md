# Existence and generic inefficiency of the bilateral k-double auction

For every $k$ strictly between $0$ and $1$, the bilateral $k$-double auction has a continuum of equilibria in increasing differentiable strategies, but for generic value distributions none of them attains the maximal expected gains from trade achievable by incentive-compatible, individually rational mechanisms without an expected subsidy.

**Setting.** Consider the [k-double auction](k-double-auction-model.md) with one buyer and one seller and fixed $k\in(0,1)$. The buyer's value $V$ and the seller's cost $C$ are independent with distributions $F_1,F_2$ on $[0,1]$ whose densities are continuously differentiable and positive on $[0,1]$; traders are risk neutral. A regular equilibrium is a Bayes-Nash equilibrium in which both traders use strictly increasing differentiable strategies on the range of types that trade with positive probability.

**Theorem (Satterthwaite and Williams 1989).**

- For every such pair $(F_1,F_2)$ and every $k\in(0,1)$ there exists a one-parameter family of regular equilibria.
- For generic pairs $(F_1,F_2)$, in the topological sense made precise in the source, no equilibrium of the $k$-double auction, for any $k\in(0,1)$, maximizes ex ante expected gains from trade among incentive-compatible, individually rational mechanisms that run no expected deficit. With an outside subsidy the benchmark would be full ex post efficiency instead.

## Expansion

- Reduce the regular equilibria to a pair of first-order differential equations linking the inverse bid and ask functions, with $k$ weighting the price impact of each trader's offer.
- Show that solutions of this system through a one-parameter family of initial conditions remain increasing and satisfy the boundary conditions, giving the continuum.
- Compare the equilibrium trading region with the second-best region of Myerson and Satterthwaite, which is computed under the no-deficit condition, and show that they coincide only on a nongeneric set of distributions, the uniform case with $k=1/2$ being an exception.

## Depends on

- [k-double auction](k-double-auction-model.md)

## Proof depends on

- [k-double auction](k-double-auction-model.md)

## Sources

- M. A. Satterthwaite and S. R. Williams, Bilateral trade with the sealed bid k-double auction: Existence and efficiency, Journal of Economic Theory 48(1) (1989) 107-133: [doi:10.1016/0022-0531(89)90121-x](https://doi.org/10.1016/0022-0531(89)90121-x).
