# Easley-O'Hara: no-trade intervals carry information

When it is uncertain whether an information event occurred, an interval without trade is evidence that none occurred, and market makers' beliefs move accordingly. If no trade occurs from the start of the day, the bid-ask spread narrows and the quotes approach the no-event value; after earlier trades a quiet interval can widen the spread.

**Setting.** At the start of a day an information event occurs with probability $\alpha\in(0,1)$; given an event, the value is $V_L$ with probability $\delta\in(0,1)$ and $V_H>V_L$ otherwise; with no event the value is $V^\ast=\delta V_L+(1-\delta)V_H$. In each interval one trader is selected. Given an event the trader is informed with probability $\mu\in(0,1)$ and trades in the direction of the signal; uninformed traders buy and sell with probability $\varepsilon/2$ each and do not trade with probability $1-\varepsilon$, where $\varepsilon\in(0,1)$. Conditional on the day's state, fresh trader types and uninformed actions are drawn independently in each interval. A competitive market maker quotes $\mathrm{ask}=\mathbb{E}[V\mid\text{history},\text{buy}]$ and $\mathrm{bid}=\mathbb{E}[V\mid\text{history},\text{sell}]$.

**Theorem (Easley and O'Hara 1992).** After any history, a no-trade interval multiplies the odds of an event against no event by $1-\mu<1$ and leaves the conditional odds of $V_H$ against $V_L$ unchanged. After $j$ consecutive no-trade intervals at the start of the day, the posterior probability of no event is

$$
\pi_j=\frac{1-\alpha}{(1-\alpha)+\alpha(1-\mu)^j},
$$

which increases strictly to $1$, and the spread $\mathrm{ask}_j-\mathrm{bid}_j$ is strictly decreasing in $j$ with

$$
\lim_{j\to\infty}\mathrm{ask}_j=\lim_{j\to\infty}\mathrm{bid}_j=V^\ast .
$$

**Proof idea.** No trade has probability $1-\varepsilon$ without an event and $(1-\mu)(1-\varepsilon)$ with one; it is equally likely under $V_H$ and $V_L$. The ask is $V^\ast+w(\pi)\big(\mathbb{E}[V\mid\text{event},\text{buy}]-V^\ast\big)$ with a weight $w$ strictly decreasing in $\pi$ and a positive bracket; the bid is symmetric.

## Depends on

None.

## Proof depends on

None.

## Sources

- [D. Easley and M. O'Hara, Time and the process of security price adjustment, Journal of Finance 47 (1992), 577-605](https://doi.org/10.1111/j.1540-6261.1992.tb04402.x)
