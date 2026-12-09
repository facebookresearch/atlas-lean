# All-active equilibrium in a linear Cournot oligopoly

Let $n \ge 1$ firms each choose a real quantity $q_i \ge 0$, without capacity limits. Set $Q = \sum_{j=1}^n q_j$ and let the inverse demand be $P(Q) = \max\{a-bQ,0\}$ with $a,b>0$. Firm $i$ has constant marginal cost $0<c_i<a$ and maximizes $q_i(P(Q)-c_i)$. Assume $a-(n+1)c_i+\sum_{j=1}^n c_j>0$ for every $i$. The unique pure Nash equilibrium is the profile with quantities

$$
q_i^\star = \frac{a-(n+1)c_i+\sum_{j=1}^n c_j}{(n+1)b}, \qquad i=1,\ldots,n.
$$

## Depends on

- [Pure Nash equilibrium](../../../GameTheory/noncooperative-games/potential-games/is-pure-nash.md) (with costs equal to negative profits).

## Proof depends on

- [Coordinatewise maxima of a concave potential](coordinatewise-maxima-of-a-concave-potential.md), for the auxiliary game with affine, **unclipped** inverse demand.

## Sources

- M. J. Todd, *Computation, Multiplicity, and Comparative Statics of Cournot Equilibria in Integers*, Mathematics of Operations Research 41 (2016), 1125–1134, [doi:10.1287/moor.2015.0771](https://doi.org/10.1287/moor.2015.0771). In the [Cornell author version dated September 22, 2014](https://people.orie.cornell.edu/miketodd/cournotnnn.pdf), §2, Proposition 1 (p. 3) identifies the clipped and unclipped equilibrium sets, and Theorem 1(a) and the unique real fixed point and active-set formula (pp. 4–5) give the displayed quantities with zero quadratic cost and all $n$ firms active.
- D. Monderer and L. S. Shapley, [*Potential Games*](https://www.tau.ac.il/~mansour/sem-game-02-03/monderer-potential-96.pdf), Games and Economic Behavior 14 (1996), 124–143, equations (1.2)–(1.3): for the auxiliary game with price $a-bQ$, the exact potential is the quadratic

    $$
    aQ - \frac{b}{2}\left(Q^2 + \sum_{i=1}^n q_i^2\right) - \sum_{i=1}^n c_i q_i.
    $$

    This is not a claim of exactness for the clipped payoffs.
