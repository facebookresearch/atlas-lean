# A blockholder's objective in the multiple-blockholder model

In the Edmans–Manso model, let $a \ge 0$ be the manager's private action and
$b = (b_1, \ldots, b_I)$ the blockholders' public actions, with $b_j \ge 0$ for every $j$.
Let the trading stage following $b$ be given by orders
$x_j^b(v)$, when firm value is $v$, and a pricing rule $P^b(y)$, when the order flow is $y$;
neither depends on the manager's private action. With
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent, firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_j b_j) + \tilde\eta$ and price
$\tilde p = P^b(\sum_j x_j^b(\tilde v) + \tilde\varepsilon)$, blockholder $i$ obtains her trading
profit plus the fundamental value of her $\beta / I$ shares less her cost,

$$E\bigl[x_i^b(\tilde v)(\tilde v - \tilde p)\bigr] + E\left[\frac{\beta}{I} \tilde v\right]
  - b_i,$$

with the expected trading profit read as $0$ when it does not exist. When the trading profit
$x_i^b(\tilde v)(\tilde v - \tilde p)$ is integrable, this is the expected payoff
$E[x_i^b(\tilde v)(\tilde v - \tilde p) + (\beta / I) \tilde v - b_i]$.

For the expected trading profit in the linear equilibrium when the first-stage actions equal
the conjectures, see [Trading equilibrium with several informed blockholders](kyle-equilibrium-with-multiple-blockholders.md).

## Remarks

The source's claims beyond the statement above. Edmans and Manso (§2, pp. 2402–2405,
and §2.2, proof of Proposition 3, before (13)) have each risk-neutral blockholder $i$ choose
$b_i$ to maximize this objective, with the trading stage in linear equilibrium.

## Sources

- A. Edmans and G. Manso, [Governance Through Trading and Intervention: A Theory of Multiple Blockholders](https://alexedmans.com/wp-content/uploads/2024/06/MB.pdf), *The Review of Financial Studies* 24(7), 2011, 2395–2428, §2, pp. 2402–2405, §2.1, (6), and §2.2, proof of Proposition 3, (13).
- [Authors' manuscript with online appendix](https://faculty.haas.berkeley.edu/manso/mb.pdf), §2, pp. 7–9, and §2.2, p. 12, text before (13).
