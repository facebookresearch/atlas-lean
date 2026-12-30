# The manager's objective in the multiple-blockholder model

In the Edmans–Manso model, let $a \ge 0$ be the manager's private action and
$b = (b_1, \ldots, b_I)$ the blockholders' public actions, with $b_j \ge 0$ for every $j$.
Let the trading stage following $b$ be given by orders
$x_i^b(v)$, when firm value is $v$, and a pricing rule $P^b(y)$, when the order flow is $y$;
neither depends on the manager's private action. With
$\tilde\eta \sim N(0, \sigma_\eta^2)$ and $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$
independent, firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_i b_i) + \tilde\eta$ and price
$\tilde p = P^b(\sum_i x_i^b(\tilde v) + \tilde\varepsilon)$, the manager obtains
$\alpha E[\tilde p] - a$, with $E[\tilde p]$ read as $0$ when it does not
exist. When $\tilde p$ is integrable, this is the expected payoff $E[\alpha \tilde p - a]$.

## Remarks

The source's claims beyond the statement above. Edmans and Manso (§2, pp. 2402–2405,
and §2.2, (10)–(12)) have the risk-neutral manager choose $a$ to maximize this objective,
with the trading stage in linear equilibrium.

## Sources

- A. Edmans and G. Manso, [Governance Through Trading and Intervention: A Theory of Multiple Blockholders](https://alexedmans.com/wp-content/uploads/2024/06/MB.pdf), *The Review of Financial Studies* 24(7), 2011, 2395–2428, §2, pp. 2402–2405, and §2.2, proof of Proposition 3, (10).
- [Authors' manuscript with online appendix](https://faculty.haas.berkeley.edu/manso/mb.pdf), §2, pp. 7–9, and §2.2, p. 11, (10)–(12).
