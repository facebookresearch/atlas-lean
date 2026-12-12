# Kyle Sequential Auction Model

All agents are risk neutral. A risky asset has liquidation value $\tilde{v}$, normally distributed with mean $p_0$ and variance $\Sigma_0>0$.

**Single auction.** Noise traders submit a market order $\tilde{u}$, normally distributed with mean zero and variance $\sigma_u^2>0$ and independent of $\tilde{v}$. The insider observes $\tilde{v}$ and submits a market order $\tilde{x}=X(\tilde{v})$. Market makers observe only the total order flow $\tilde{y}=\tilde{x}+\tilde{u}$ and set the price $\tilde{p}=P(\tilde{y})$. The insider's profit is $\tilde{\pi}=(\tilde{v}-\tilde{p})\,\tilde{x}$. An equilibrium is a pair of measurable functions $(X,P)$ such that

- profit maximization: for every value $v$ and every alternative trading strategy $X'$, the strategy $X$ gives conditional expected profit $E[\tilde{\pi}\mid\tilde{v}=v]$ at least as large as $X'$ does;

- market efficiency: $P(\tilde{y})=E[\tilde{v}\mid\tilde{y}]$, so market makers earn zero expected profit.

An equilibrium is linear if $X$ and $P$ are affine functions.

**Sequential auctions.** Trading takes place at times $0=t_0 < t_1 < \dots < t_N=1$. At auction $n$ the noise traders submit $\Delta\tilde{u}_n=\tilde{u}(t_n)-\tilde{u}(t_{n-1})$, where $\tilde{u}$ is a Brownian motion with variance $\sigma_u^2$ per unit time independent of $\tilde{v}$; the insider submits $\Delta\tilde{x}_n=\tilde{x}_n-\tilde{x}_{n-1}$ based on $\tilde{v}$ and past prices; and market makers set the price from the history of order flow,

$$
\tilde{p}_n=E\bigl[\tilde{v}\mid\tilde{x}_1+\tilde{u}_1,\dots,\tilde{x}_n+\tilde{u}_n\bigr].
$$

The insider maximizes the expected total profit $E\bigl[\sum_{k=1}^N(\tilde{v}-\tilde{p}_k)\Delta\tilde{x}_k\bigr]$ from each auction onward.

## Depends on

- [Expected Utility Representation](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Sources

- Albert S. Kyle, "Continuous Auctions and Insider Trading", *Econometrica* 53(6):1315–1335, 1985, [doi:10.2307/1913210](https://doi.org/10.2307/1913210).
