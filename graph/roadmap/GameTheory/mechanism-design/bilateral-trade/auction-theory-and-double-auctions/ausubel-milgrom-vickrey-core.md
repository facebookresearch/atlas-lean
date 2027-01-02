# Vickrey outcome in the core iff bidders are substitutes

The Vickrey outcome of a package auction lies in the core whenever every bidder has gross-substitutes valuations; conversely, a single non-substitutes valuation allows additive rivals to be chosen so that Vickrey payments fall outside the core.

**Setting.** A finite set $G$ of items is sold to a finite set $N$ of bidders with $|N|\geq2$; the seller values every package at $0$. Bidder $i$ has a valuation $v_i:2^G\to\mathbb R_{\geq0}$ with $v_i(\emptyset)=0$ that is monotone, $v_i(S)\leq v_i(T)$ for $S\subseteq T$ (free disposal), and quasilinear utility. For $L\subseteq N$ let $w(L)$ be the maximal total value of an allocation of $G$ to the bidders in $L$. The core consists of payoff vectors $(\pi_0,(\pi_i)_{i\in N})$, where $\pi_0$ is the seller's revenue, with $\pi_0+\sum_{i\in N}\pi_i=w(N)$ and $\pi_0+\sum_{i\in L}\pi_i\geq w(L)$ for all $L\subseteq N$, with $\pi_i\geq0$ for every bidder $i$ (coalitions without the seller have worth zero). The Vickrey payoff of bidder $i$ is $w(N)-w(N\setminus\{i\})$.

**Theorem (Ausubel and Milgrom).**

- If every bidder's valuation satisfies [gross substitutes](../../combinatorial-auctions/gross-substitutes-valuation.md), then $w$ is bidder-submodular, the bidders-are-substitutes condition holds, and the Vickrey payoff vector lies in the core.
- Suppose there are at least four bidders and the admissible valuations include all additive valuations. If some bidder's valuation $v_1$ is not a gross-substitutes valuation, then there exist additive valuations for three other bidders such that the Vickrey payoff vector is not in the core when all remaining bidders have the zero valuation. Free disposal is needed here: for three items, the valuation that is $1$ on single items and on the whole set and $0$ otherwise is not a gross-substitutes valuation, but against additive rivals it gives the same coalitional values as a unit-demand valuation.

Here bidders are substitutes if $w(N)-w(N\setminus L)\geq\sum_{i\in L}\big(w(N)-w(N\setminus\{i\})\big)$ for all $L\subseteq N$, which is equivalent to Vickrey payoffs lying in the core.

## Expansion

- Show that Vickrey payoffs lie in the core iff the bidders-are-substitutes inequality holds for every coalition.
- Use the gross-substitutes property to prove that $L\mapsto w(L)$ is submodular, which implies the inequality.
- For the converse, take a violation of gross substitutes for $v_1$ at some price vector and construct additive rivals whose presence creates a coalition blocking the Vickrey outcome.

## Depends on

- [Gross substitutes valuation](../../combinatorial-auctions/gross-substitutes-valuation.md)

## Proof depends on

- [Gross substitutes valuation](../../combinatorial-auctions/gross-substitutes-valuation.md)

## Sources

- L. M. Ausubel and P. Milgrom, The Lovely but Lonely Vickrey Auction, in P. Cramton, Y. Shoham and R. Steinberg (eds.), Combinatorial Auctions, MIT Press (2006) 17-40: [doi:10.7551/mitpress/9780262033428.003.0002](https://doi.org/10.7551/mitpress/9780262033428.003.0002).
