# Competitive bidding with proprietary information

In a first-price common-value auction with one informed bidder and uninformed rivals, the uninformed bidders earn zero expected profit, the informed bidder bids the conditional mean of the value given that her estimate is lower, and the highest uninformed bid mimics her bid distribution.

**Setting.** An object has common value $V$ with $\mathbb E|V|<\infty$. Bidder $0$ observes a private signal $X$; bidders $1,\dots,n$ with $n\geq1$ observe nothing beyond the prior. Let $H=\mathbb E[V\mid X]$ and assume $H$ has a continuous distribution function $F_H$ with a finite lowest support point $\underline h$. The auction is first-price sealed-bid: the highest bid wins and pays its bid, bids below some fixed number $r\leq\underline h$ are not allowed, ties are broken uniformly at random, and every bidder is risk neutral.

**Theorem (Engelbrecht-Wiggans, Milgrom and Weber 1983).**

- In every equilibrium each uninformed bidder's expected profit is zero.
- There is an equilibrium in which the informed bidder bids $\beta(H)$, where

$$ \beta(h)=\mathbb E[H\mid H\leq h]\ \text{for }F_H(h)>0,\qquad\beta(\underline h)=\underline h, $$

and the uninformed bidders randomize so that the highest uninformed bid has the same distribution as $\beta(H)$.

- In every equilibrium the distributions of the informed bid and of the highest uninformed bid are as above, and the informed bidder's expected profit is $\mathbb E\big[(H-\beta(H))F_H(H)\big]$.

**Remark.** Without a lower bound for the bids there are other equilibria. Let $V=X$ be uniform on $(0,1]$, let $n=1$ and put $B(t)=\tfrac t2-\tfrac1t$. If the informed bidder bids $B(V)$ and the uninformed one $B(U)$ with an independent uniform $U$, each bid is a best response, and the uninformed bidder's expected profit is $1$.

## Expansion

- No bid below $\underline h$ wins. Otherwise every bidder could win at such a price and would have a positive expected profit. Since bids are bounded below, the bidders would then have the same lowest bid, below $\underline h$, and each would make it with positive probability; a slightly higher bid would be better.

- Show that an uninformed bidder's profit from any bid $b$ is $\mathbb E[(H-b)\mathbf 1\{\text{win}\}]$ and that equilibrium forces this to be nonpositive for all $b$ in the support and zero on it.
- Derive from the zero-profit condition that the informed bid satisfies $\mathbb E[H\mid\beta(H)\leq b]=b$ for the bids $b$ in the support with $\Pr(\beta(H)\leq b)>0$, giving the formula for $\beta$ above $\underline h$; the value at $\underline h$ follows by continuity.
- Show that the informed bidder's indifference conditions pin down the distribution of the highest uninformed bid as that of $\beta(H)$, and compute her profit from $\Pr(\text{win}\mid H=h)=F_H(h)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Engelbrecht-Wiggans, P. R. Milgrom and R. J. Weber, Competitive bidding and proprietary information, Journal of Mathematical Economics 11(2) (1983) 161-169: [doi:10.1016/0304-4068(83)90034-4](https://doi.org/10.1016/0304-4068(83)90034-4).
