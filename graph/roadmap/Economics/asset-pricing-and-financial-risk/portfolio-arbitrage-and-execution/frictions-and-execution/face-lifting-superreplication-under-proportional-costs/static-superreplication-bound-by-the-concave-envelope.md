# Static superreplication bound by the concave envelope

In the setting of [trading strategies and superreplication prices under proportional transaction costs](trading-strategies-and-superreplication-prices.md), let $g : (0, \infty) \to \mathbb R$ be measurable and let $\hat g$ be its concave envelope, the smallest concave function $(0, \infty) \to (-\infty, \infty]$ with $\hat g \ge g$. If $\hat g(S_0) < \infty$, then $\hat g$ is finite on $(0, \infty)$, its right derivative $\hat g'_+(S_0)$ exists, and there is a constant $J > 0$ such that for every $\varepsilon \in (0, 1/2]$

$$p^{\mathrm{st}}_\varepsilon(g(S_T)) \le \hat g(S_0) + J \varepsilon .$$

If $\hat g(S_0) = \infty$ the bound holds trivially.

## Depends on

- [Trading strategies and superreplication prices under proportional transaction costs](trading-strategies-and-superreplication-prices.md)

## Proof depends on

- [Trading strategies and superreplication prices under proportional transaction costs](trading-strategies-and-superreplication-prices.md)

## Proof

*Finiteness.* $\hat g > -\infty$ because $\hat g \ge g$. If $\hat g(y) = \infty$ for some $y \ne S_0$, take $x$ on the other side of $S_0$ from $y$; concavity gives $\hat g(S_0) \ge \lambda \hat g(x) + (1 - \lambda) \hat g(y) = \infty$ for the $\lambda \in (0, 1)$ with $S_0 = \lambda x + (1 - \lambda) y$, a contradiction. A finite concave function on an open interval has finite one-sided derivatives at every point, and $\hat g(x) \le \hat g(S_0) + \hat g'_+(S_0)(x - S_0)$ for all $x > 0$. Write $c = \hat g'_+(S_0)$, so $\hat g(S_0) + c (S_T - S_0) \ge g(S_T)$.

*Static hedge.* Let $\beta = c / (1 - \varepsilon)$ if $c \ge 0$ and $\beta = c / (1 + \varepsilon)$ if $c < 0$, so that $\beta - \varepsilon |\beta| = c$ and $|\beta| \le 2 |c|$. Then

$$\beta (S_T - S_0) - \varepsilon |\beta| (S_0 + S_T) = c (S_T - S_0) - 2 \varepsilon |\beta| S_0,$$

so $x = \hat g(S_0) + 2 \varepsilon |\beta| S_0$ satisfies $x + V(\beta 1_{(0, T)}) \ge g(S_T)$, and

$$p^{\mathrm{st}}_\varepsilon(g(S_T)) \le \hat g(S_0) + 2 \varepsilon |\beta| S_0 \le \hat g(S_0) + 4 \varepsilon |c| S_0.$$

The constant $J = 4 |c| S_0 + 1 > 0$ does not depend on $\varepsilon$.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Proposition 2.20 and its proof.
