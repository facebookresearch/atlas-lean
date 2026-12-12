# Kranton–Minehart buyer–seller networks

In a bipartite buyer–seller network, an ascending-price auction implements the efficient matching at minimal Walrasian prices, so each buyer earns its marginal contribution, and when only buyers pay for links the efficient network is an equilibrium.

**Setting.** There are buyers $B$ and sellers $S$, finite and nonempty. Each seller has one indivisible unit valued at $0$; each buyer demands one unit and has value $v_i\ge 0$. A network is a bipartite graph $g\subseteq B\times S$, and an allocation is a matching contained in $g$. Let $W(g,v)$ be the maximal total value $\sum v_i$ over buyers matched in $g$. In the ascending-price auction, a common clock price rises at sellers facing excess demand, buyers drop out, and the auction ends when demand can be met; ties are broken so that the final assignment is an efficient matching supported by the final prices. The precise rule is the exact auction for unit demand named in the Expansion. In the link game, buyers first choose links at cost $c>0$ each, values are then drawn i.i.d. from a continuous distribution $F$ on $[0,\bar v]$, and the auction is run.

**Theorem (Kranton and Minehart 2001).**

1. For every $g$ and $v$, bidding up to one's value is an ex post equilibrium of the ascending auction; the resulting allocation attains $W(g,v)$, prices are the minimal Walrasian prices, and each buyer's surplus equals $W(g,v)-W(g,v_{-i})$, where $v_{-i}$ sets $v_i=0$.
2. When only buyers incur link costs, every network maximising $\mathbb E[W(g,v)]-c\,|g|$ is a pure-strategy equilibrium of the buyers' link game.

## Expansion

- Identify the auction with the version in continuous prices of the Demange–Gale–Sotomayor exact auction for unit-demand assignment (values need not be integers), which terminates at the minimal Walrasian price vector.
- For unit-demand assignment, minimal Walrasian prices coincide with Vickrey payments, giving truthful bidding and the marginal-contribution surplus.
- In the link game each buyer's expected payoff equals its expected marginal contribution net of its link costs, so the buyers' game is aligned with total surplus.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kranton, R. E. and Minehart, D. F. (2001). A theory of buyer-seller networks. American Economic Review 91(3), 485–508. [doi:10.1257/aer.91.3.485](https://doi.org/10.1257/aer.91.3.485)
