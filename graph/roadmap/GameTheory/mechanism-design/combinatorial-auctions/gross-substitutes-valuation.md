# Gross-substitutes valuation

A valuation $v$ on bundles of items satisfies *gross substitutes* if for any price vectors $p \le q$ and any bundle $S$ demanded at $p$, there is a bundle demanded at $q$ containing every item $j \in S$ with $p_j = q_j$: raising some prices does not reduce demand for items whose prices are unchanged. Additive, unit-demand and downward-sloping valuations are gross substitutes.

Here $v$ is a function on the subsets of a finite set of items with $v(\emptyset)=0$, and a bundle $S$ is *demanded* at $p$ if it maximizes $v(S)-\sum_{j\in S}p_j$; such a bundle exists at every $p$ because there are finitely many. The definition does not need $v$ to be monotone. In the labor-market reading of Kelso and Crawford the items are workers, the buyer is a firm, and the prices are salaries.

## Depends on

- [Combinatorial auction LP relaxation and its dual](combinatorial-auction-lp-relaxation-and-walrasian-equilibrium.md)

## Sources

- Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", Econometrica, 1982.
- Faruk Gul and Ennio Stacchetti, "Walrasian Equilibrium with Gross Substitutes", Journal of Economic Theory, 1999.
- Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Algorithmic Game Theory, Cambridge University Press, 2007.
