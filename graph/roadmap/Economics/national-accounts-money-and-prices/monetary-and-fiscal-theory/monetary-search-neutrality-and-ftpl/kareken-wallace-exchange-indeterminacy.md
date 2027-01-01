# Kareken-Wallace exchange rate indeterminacy

In a two-country overlapping-generations economy where everyone may hold either fiat currency, if a monetary equilibrium exists then every constant exchange rate is an equilibrium exchange rate, so the exchange rate is indeterminate without portfolio restrictions.

**Setting.** In a deterministic economy with perfect foresight, two-period-lived agents in two countries trade a single good and may hold currency 1 or 2 in any nonnegative amounts. Currency stocks $H^1,H^2>0$ are constant. Let $S_t>0$ be aggregate real saving of the young in a stationary monetary equilibrium (a function of the real return), and let $e_t=p^1_t/p^2_t$ be the exchange rate.

**Theorem (Kareken and Wallace 1981).** In any equilibrium where both currencies are held, $p^1_t/p^1_{t+1}=p^2_t/p^2_{t+1}$, so $e_t$ is constant. If a stationary monetary equilibrium with world real balances $S>0$ exists, then for every $e\in(0,\infty)$ the prices

$$
p^1=\frac{H^1+eH^2}{S},\qquad p^2=\frac{p^1}{e}
$$

constitute an equilibrium with the same aggregate real balances and the same consumption of all agents who are young at the first date or later; hence the equilibrium exchange rate is indeterminate. The initial old together consume $S$ out of their money, too. An initial old agent with the holdings $(h^1,h^2)$ gets the share

$$
\frac{h^1+eh^2}{H^1+eH^2},
$$

which does not depend on $e$ if all initial old hold the two currencies in the same proportion. Otherwise $e$ redistributes among them, unless transfers offset this.

**Proof sketch.** Both currencies held requires equal gross returns, giving constant $e$. Agents care only about total real balances, which equal $(H^1+eH^2)/p^1=S$ at the stated prices, so the money market clears for every $e>0$. Agents who are young at the first date or later face the same real returns for every $e$ and choose the same consumption; only the initial old start with given nominal holdings.

## Depends on

- [Wallace Modigliani-Miller theorem for open-market operations](wallace-open-market-irrelevance.md)

## Proof depends on

None.

## Sources

- John Kareken and Neil Wallace, On the indeterminacy of equilibrium exchange rates, Quarterly Journal of Economics 96(2), 207-222, 1981: [doi:10.2307/1882388](https://doi.org/10.2307/1882388)
