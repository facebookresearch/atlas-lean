# Trading equilibrium with several informed blockholders

In [The Edmans–Manso model of multiple blockholders](blockholder-model.md) with $I \ge 1$ blockholders, let $\hat a \ge 0$ and $\hat b_1, \ldots, \hat b_I \ge 0$ be the market maker's and blockholders' conjectures about the first-stage actions. Write

$$
\mu = \varphi_a \log(1 + \hat a) + \varphi_b \log\Bigl(1 + \sum_i \hat b_i\Bigr),
\qquad \lambda = \frac{\sqrt I}{I + 1}\,\frac{\sigma_\eta}{\sigma_\varepsilon},
\qquad \gamma = \frac{1}{\sqrt I}\,\frac{\sigma_\varepsilon}{\sigma_\eta}.
$$

Orders $x_i$ and a pricing rule $P$ form a linear trading equilibrium for these conjectures if and only if, for every blockholder $i$, every firm value $v \in \mathbb R$ and every order flow $y \in \mathbb R$,

$$
x_i(v) = \gamma(v - \mu), \qquad P(y) = \mu + \lambda y.
$$

The unique linear equilibrium is therefore symmetric. Write $\tilde v$ for realized firm value and $\tilde p$ for the resulting price. When the first-stage actions equal the conjectures, each blockholder's expected trading profit in this equilibrium is

$$
E[x_i(\tilde v)(\tilde v - \tilde p)] = \frac{\sigma_\eta\sigma_\varepsilon}{\sqrt I\,(I + 1)}.
$$

For every private action $a \ge 0$ and all public actions $b_1, \ldots, b_I \ge 0$, whether or not they equal the conjectures, price informativeness under this trading profile is $E[d\tilde p / d\tilde v] = I/(I + 1)$.

## Sources

- A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple Blockholders", *Review of Financial Studies* 24(7):2395–2428, 2011, [doi:10.1093/rfs/hhq145](https://doi.org/10.1093/rfs/hhq145), Propositions 1 and 2 (equations (2)–(6)) with proofs in the online appendix; locators refer to the authors’ manuscript marked as forthcoming in the journal.
