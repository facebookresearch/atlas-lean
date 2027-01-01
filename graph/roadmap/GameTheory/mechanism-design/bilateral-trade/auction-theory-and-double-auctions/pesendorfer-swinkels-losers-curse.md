# Loser's curse and information aggregation

In the uniform-price auction of $k$ identical common-value units among $n$ unit-demand bidders, the price converges to the true value if and only if both the number of units and the number of losing bidders grow without bound.

**Setting.** There are $k$ identical units and $n>k$ risk-neutral bidders, each wanting at most one unit. The common value $V$ has a distribution on $[0,1]$ with a positive density. Given $V=v$, signals $X_1,\dots,X_n$ are independent with density $f(\cdot\mid v)$ on $[0,1]$, where $f$ is continuous and positive on $[0,1]^2$ and has the strict monotone likelihood ratio property. The $k$ highest bidders win and each pays the $(k+1)$-st highest bid. Let $p_{k,n}$ be the price in the symmetric equilibrium in strictly increasing strategies (which is the unique symmetric equilibrium).

**Theorem (Pesendorfer and Swinkels 1997).** Along any sequence $(k_r,n_r)$ with $1\leq k_r<n_r$, the price $p_{k_r,n_r}$ converges in probability to $V$ for every distribution of $V$ in the class above if and only if

$$ k_r\to\infty\quad\text{and}\quad n_r-k_r\to\infty. $$

## Expansion

- Characterize the symmetric equilibrium bid as $b(x)=\mathbb E[V\mid X_1=x,\,Y_k=x]$, where $Y_k$ is the $k$-th highest rival signal, so a bidder conditions both on winning and on losing.
- If $k$ stays bounded, show the winner's curse keeps bids from tracking $V$; if $n-k$ stays bounded, show the loser's curse does the same.
- When both grow, show that the $(k+1)$-st highest of the $n$ signals, whose owner sets the price, estimates a quantile that identifies $V$, by concentration of the number of signals in the relevant tail also when $k/n$ tends to $0$ or $1$; so the price converges to $V$.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Pesendorfer and J. M. Swinkels, The Loser's Curse and Information Aggregation in Common Value Auctions, Econometrica 65(6) (1997) 1247-1281 (no verified DOI available).
- Related record: [IDEAS/RePEc author page of J. M. Swinkels](https://ideas.repec.org/e/psw7.html), which lists the article.
