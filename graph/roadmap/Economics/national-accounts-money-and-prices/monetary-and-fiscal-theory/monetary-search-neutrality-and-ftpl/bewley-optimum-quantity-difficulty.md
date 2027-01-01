# Bewley difficulty with the optimum quantity of money

With infinitely lived agents facing uninsurable idiosyncratic endowment risk and money as the only asset, no stationary monetary equilibrium exists when money pays a real return equal to the rate of time preference, or a return just below it. So the Friedman rule cannot be implemented exactly, and not approximately either for a fixed discount factor.

**Setting.** A continuum of agents with utility $\mathbb{E}\sum_t\beta^tu(c_t)$, $\beta\in(0,1)$, $u$ continuous, strictly increasing, strictly concave, bounded, and $C^1$ on $(0,\infty)$; endowments $e_t\ge0$ i.i.d. across agents and time, with finitely many values of positive probability, at least two of them different; the lowest and the highest of these values are $\underline e$ and $\max e$, and $u'(0)$ stands for $u'(0^+)\in(0,\infty]$; money holdings $m_t\ge0$ (no borrowing), with $c_t+m_{t+1}=Rm_t+e_t-\tau$. The government shrinks the money stock by lump-sum taxes $\tau\ge0$ so that the gross real return on money is $R$. In a stationary monetary equilibrium the distribution of real balances is invariant, its mean $\bar m$ is finite and positive and equals the real money supply, and $\tau=(R-1)\bar m$.

**Theorem (after Bewley 1983).**

- (a) If $\beta R=1$, there is no stationary monetary equilibrium.
- (b) There is $\hat R<1/\beta$ such that there is none for $R\in(\hat R,1/\beta)$ either.
- (c) With a constant money stock, that is $R=1$ and $\tau=0$, there is a stationary monetary equilibrium if $\beta\,\mathbb{E}[u'(e)]>u'(\max e)$. This holds for $\beta$ close to $1$. So for every $\varepsilon>0$ there is, if $\beta$ is close enough to $1$, a stationary monetary equilibrium with $0<1/\beta-R<\varepsilon$. By (b) this is not so for a fixed $\beta$ and $R$ close to $1/\beta$.

## Expansion

- At $\beta R=1$, saving a little more is feasible if $c_t>0$, so $u'(c_t)\ge\mathbb{E}_t[u'(c_{t+1})]$; if $c_t=0$, this holds because $u'\le u'(0)$. By the conditional Jensen inequality every truncation $\min(u'(c_t),K)$ is then a bounded supermartingale. In an invariant distribution its mean is constant, so it is a martingale; its second moment is constant too, so its increments are zero. Hence $c_t$ does not change over time.
- With constant $c$ the budget gives $Rm_t=c+\tau-e_t+m_{t+1}$, and by iteration $m_t=\sum_{j\ge0}R^{-j-1}(c+\tau-e_{t+j})$, because $R^{-T}m_{t+T}\to0$ in probability. But $m_t$ and $c$ are known at $t$ and the later endowments are independent of them, a contradiction. This is (a). The argument does not use that individual balances diverge. For general initial balances almost sure divergence is a statement of its own: the page linked below proves it if $u'(0)=\infty$ and $\tau<\underline e$. Almost sure divergence is incompatible with any stationary probability law on finite balances.
- For (b), agents must be able to pay their taxes after any run of the endowment $\underline e$. So holdings are at least $\phi=\max(0,(\tau-\underline e)/(R-1))$. In terms of $a=m-\phi\ge0$ the problem has the incomes $e_t-\min(\tau,\underline e)$ and no other tax, and the mean of $a$ is $\min(\tau,\underline e)/(R-1)\le\underline e/(R-1)$.
- Suppose there were equilibria for a sequence $R\uparrow1/\beta$. Their distributions of $a$ have bounded means, so along a subsequence they converge weakly, and $\min(\tau,\underline e)$ converges too. The optimal saving is a continuous function of $a$, the endowment, $R$ and $\min(\tau,\underline e)$, because utility is bounded, feasible savings are compact and the optimum is unique. So the limit distribution is invariant for the limit problem with $\beta R=1$. Its mean is finite, though perhaps zero, and the argument for (a) excludes every such distribution.
- For (c), an agent without money and with the highest endowment saves. Consumption tends to infinity with wealth, since otherwise the Euler equation $u'(c_t)=\beta\,\mathbb{E}_t[u'(c_{t+1})]$ could not hold for a long time. So large balances are run down, and there is an invariant distribution with a finite positive mean. The price level adjusts to it.

## Depends on

- [Optimality of the Friedman rule](friedman-rule-optimality.md)

## Proof depends on

- [Precautionary saving and unbounded asset accumulation when beta(1+r) >= 1](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/heterogeneous-agent-incomplete-markets/precautionary-asset-divergence.md)

## Sources

- Truman Bewley, A difficulty with the optimum quantity of money, Econometrica 51(5), 1485-1504, 1983: [doi:10.2307/1912286](https://doi.org/10.2307/1912286)
- Edward J. Green and Ruilin Zhou, Money as a mechanism in a Bewley economy, Federal Reserve Bank of Chicago working paper 2002-15: [pdf](https://www.chicagofed.org/~/media/publications/working-papers/2002/wp2002-15-pdf.pdf), footnote 2, for what Bewley shows near $1/\beta$
