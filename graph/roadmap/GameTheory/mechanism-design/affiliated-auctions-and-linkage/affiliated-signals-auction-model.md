# Affiliated signals auction model

**Affiliation.** For $z,z'\in\mathbb{R}^k$ write $z\vee z'$ and $z\wedge z'$ for the componentwise maximum and minimum. Random variables $Z=(Z_1,\dots,Z_k)$ with joint density $f$ on a product of intervals are **affiliated** if

$$
f(z\vee z')\,f(z\wedge z')\ge f(z)\,f(z')\qquad\text{for all } z,z'.
$$

**The symmetric model.** A single indivisible object is sold to $n$ risk-neutral bidders. Bidder $i$ privately observes a real signal $X_i$, and $S=(S_1,\dots,S_m)$ collects further real random variables observed by no bidder. The value of the object to bidder $i$ is

$$
V_i=u\bigl(S,X_i,\lbrace X_j\rbrace_{j\ne i}\bigr),
$$

where the same function $u$ applies to every bidder, is symmetric in its last $n-1$ arguments, nonnegative, continuous and nondecreasing in all its arguments, and has $\mathbb{E}[V_i]\lt\infty$. The joint density of $(S,X_1,\dots,X_n)$ is symmetric in the signals, and these variables are affiliated. A bidder who wins at price $p$ receives $V_i-p$ and a bidder who loses receives $0$. The seller may also hold a real signal $X_0$, and in that case $(S,X_0,X_1,\dots,X_n)$ is assumed affiliated.

**Auction formats.** In the **first-price** sealed-bid auction the highest bidder wins and pays her bid. In the **second-price** sealed-bid auction the highest bidder wins and pays the second-highest bid. In the **Dutch** auction the price falls continuously until a bidder accepts it. In the **English** auction the price rises continuously, each bidder's decision to drop out is publicly observed, and the last remaining bidder wins at the price at which the second-to-last bidder dropped out. A **revelation policy** of the seller is a commitment, made before bidding, to publicly announce a function of $X_0$.

An equilibrium is a Bayesian Nash equilibrium of the auction game: a profile of bidding strategies, each mapping a bidder's information to her bids, such that each bidder's strategy maximizes her expected payoff given her own signal and the others' strategies. A **symmetric equilibrium** is one in which all bidders use the same bidding strategy.

## Sources

- Paul R. Milgrom and Robert J. Weber, "A Theory of Auctions and Competitive Bidding", *Econometrica* 50(5):1089–1122, 1982, [doi:10.2307/1911865](https://doi.org/10.2307/1911865).
