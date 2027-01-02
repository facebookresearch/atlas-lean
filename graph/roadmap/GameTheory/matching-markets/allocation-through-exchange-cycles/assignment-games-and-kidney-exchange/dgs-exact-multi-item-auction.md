# Demange-Gale-Sotomayor multi-item auction

With unit-demand bidders and integer values, an ascending auction that raises prices on a minimal overdemanded set of items ends exactly at the minimum Walrasian price vector.

**Setting.** Bidders $B$ and items $S$, both finite; bidder $i$ values item $j$ at an integer $a_{ij}\ge0$ and wants at most one item. At prices $p\in\mathbb{Z}^S_{\ge0}$, bidder $i$'s demand $D_i(p)$ is the set of items maximizing $a_{ij}-p_j$ if this maximum is positive, the empty purchase if it is negative, and both kinds of option if it is $0$. A set $T\subseteq S$ is overdemanded at $p$ if the number of bidders whose demand is nonempty and contained in $T$ exceeds $|T|$. Walrasian prices admit an assignment of each bidder to a demanded option with no item assigned twice and unsold items priced $0$.

**Theorem (Demange, Gale and Sotomayor 1986).** Start at $p=0$ and, while some set is overdemanded, raise by $1$ the price of every item in a minimal overdemanded set. The process terminates after finitely many steps at the minimum Walrasian price vector, the seller-pessimal point of the assignment game core.

## Expansion

- By Hall's theorem, when no set is overdemanded, there is a feasible assignment of every bidder to a demanded option. For the auction's terminal prices, separately show that such an assignment can sell every positively priced item, using the invariant maintained by raising minimal overdemanded sets.
- Show by induction that prices never exceed the minimum Walrasian vector: raising a minimal overdemanded set by one unit keeps every coordinate at most equal to that of this vector.
- Prices are bounded by the largest value, so the process stops, and at termination prices are Walrasian, hence minimal.

## Depends on

- [Assignment game](assignment-game-model.md)

## Proof depends on

- [Lattice structure of the assignment game core](shapley-shubik-core-lattice.md)

## Sources

- [Demange, Gale and Sotomayor, Multi-Item Auctions, Journal of Political Economy 94 (1986), 863-872](https://doi.org/10.1086/261411)
