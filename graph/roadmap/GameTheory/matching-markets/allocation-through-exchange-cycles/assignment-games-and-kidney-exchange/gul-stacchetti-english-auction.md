# English auction with differentiated commodities

When bidders' valuations satisfy gross substitutes, an ascending auction reaches the minimum Walrasian prices, but these prices need not give Vickrey payoffs.

**Setting.** A finite set $\Omega$ of items and a finite set $N$ of bidders with integer-valued monotone valuations $v_i:2^\Omega\to\mathbb{Z}$, $v_i(\emptyset)=0$, each satisfying gross substitutes, and quasilinear utility. Let $W(T)$ denote the maximum total value achievable by bidders in $T$.

**Theorem (Gul and Stacchetti 2000).** (i) Walrasian prices form a lattice with a minimum element $\underline p$. (ii) An ascending auction starting from zero prices, which at each step raises by one unit the prices of a set of items with maximal excess demand chosen by the source's rule, terminates at $\underline p$. Matching the Vickrey payoff vector is a separate condition, not implied by gross substitutes. Truthful demand revelation is a perfect Bayesian equilibrium in the source's auction when the minimum Walrasian prices give the Vickrey–Clarke–Groves payments. In general, an ascending auction based on demand reports cannot implement the Vickrey outcome on the full gross-substitutes domain (Theorem 6).

## Expansion

- Use the submodularity of the Lyapunov function, the sum of bidders indirect utilities plus revenue, to show Walrasian prices form a lattice under gross substitutes.
- Show each auction step decreases the Lyapunov function and never overshoots $\underline p$, generalizing the unit-demand auction.
- Explain the extra condition under which the minimum prices give Vickrey payoffs, as they do for unit demand by Leonard's theorem, and exhibit the failure under gross substitutes alone. For two goods, a bidder with additive values $2$ each and a unit-demand bidder with value $1$ for either good, the minimum prices $(1,1)$ charge the first bidder $2$, while her Vickrey payment is $1$.

## Depends on

- [Gross substitutes valuation](../../../mechanism-design/combinatorial-auctions/gross-substitutes-valuation.md)

## Proof depends on

- [Demange-Gale-Sotomayor multi-item auction](dgs-exact-multi-item-auction.md)
- [Leonard: minimum Walrasian prices are Vickrey payments](leonard-minimum-prices-vickrey.md)

## Sources

- [Gul and Stacchetti, The English Auction with Differentiated Commodities, Journal of Economic Theory 92 (2000), 66-95](https://doi.org/10.1006/jeth.1999.2580)
