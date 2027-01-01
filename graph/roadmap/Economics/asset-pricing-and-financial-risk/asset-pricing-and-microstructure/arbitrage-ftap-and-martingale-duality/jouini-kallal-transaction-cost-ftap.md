# Jouini-Kallal theorem under proportional transaction costs

When assets trade at bid and ask prices, a market with proportional transaction costs admits no free lunch exactly when some equivalent probability makes a process lying between the bid and ask prices a martingale. The frictionless theorem is the zero-spread case.

**Setting.** On $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ there is a riskless numeraire with constant price $1$ and $k$ risky assets with adapted right-continuous bid and ask processes $0<\underline{S}^j_t\le\overline{S}^j_t$ in $L^p(P)$, $1\le p<\infty$, with conjugate exponent $q$. A simple self-financing strategy buys at the ask and sells at the bid at finitely many stopping times, starting from zero wealth. Let $C$ be the convex cone of terminal numeraire positions of such strategies after liquidation, minus nonnegative claims, within $L^p$. The market has no free lunch if the $L^p$-closure of $C$ meets $L^p_+$ only at $0$.

**Theorem (Jouini and Kallal 1995).** There is no free lunch if and only if there exist a probability $Q\sim P$ with $dQ/dP\in L^q(P)$ and an adapted process $S^*$ with

$$
\underline{S}^j_t\le S^{*j}_t\le\overline{S}^j_t\qquad(0\le t\le T,\ j=1,\dots,k)
$$

such that $S^*$ is a $Q$-martingale; that is, an [equivalent martingale measure](equivalent-martingale-measure.md) for some price process inside the spread.

## Expansion

- Sufficiency: take the usual augmentation $(\mathcal{G}_t)$ of the filtration and the càdlàg martingale $M_t=E_Q[S^*_T\mid\mathcal{G}_t]$. For $t<T$ it is the limit of $S^*_r$ along rational $r\downarrow t$, and $M_T=S^*_T$, so $M$ stays inside the right-continuous spread. It need not be a version of $S^*$: if a fair $Y\in\{1,3\}$ becomes known immediately after time $0$ and the spread is $[1,3]$, then $S^*_0=2$, $S^*_t=Y$ for $t>0$ is a martingale, but $M_0=Y$.
- Every $f\in C$ is dominated by the payoff of a simple strategy from zero wealth, and this by the frictionless payoff $\sum_i\theta_i\cdot(M_{\tau_{i+1}}-M_{\tau_i})$ obtained by trading at $M$ at the same stopping times. Since $f$ is $Q$-integrable, the negative part of this sum is. Then its $Q$-expectation is zero also for unbounded positions $\theta_i$: go backwards through the trades and take conditional expectations, for each trade first on the events $\{|\theta_i|\le n\}$. So $E_Q[f]\le0$ on $C$, and by continuity on its closure.
- Necessity: by the Kreps-Yan separation theorem, no free lunch yields a strictly positive continuous linear functional on $L^p$, i.e. a density in $L^q$, nonpositive on $C$.
- Buying at the ask and selling at the bid between stopping times gives conditional inequalities between $Q$-expectations of bid and ask prices; a measurable selection then produces the martingale $S^*$ inside the spread.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Proof depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [Jouini and Kallal, Martingales and arbitrage in securities markets with transaction costs (1995)](https://doi.org/10.1006/jeth.1995.1037)
