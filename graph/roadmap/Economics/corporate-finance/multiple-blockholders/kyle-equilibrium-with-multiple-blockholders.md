# Trading equilibrium with several informed blockholders

In the [model of trading and intervention by multiple blockholders](blockholder-trading-and-intervention-model.md), with $I \ge 1$ blockholders, take conjectures $\hat a \ge 0$ and $\hat b_1, \dots, \hat b_I \ge 0$ of the market maker and the blockholders about the first-stage actions. The trading stage has a unique linear equilibrium. It is symmetric, with

$$
x_i(\tilde v) = \gamma\Bigl(\tilde v - \varphi_a\log(1 + \hat a) - \varphi_b\log\bigl(1 + \textstyle\sum_i \hat b_i\bigr)\Bigr), \qquad
\tilde p = \varphi_a\log(1 + \hat a) + \varphi_b\log\bigl(1 + \textstyle\sum_i \hat b_i\bigr) + \lambda\tilde y,
$$

$$
\lambda = \frac{\sqrt I}{I + 1}\,\frac{\sigma_\eta}{\sigma_\epsilon}, \qquad \gamma = \frac{1}{\sqrt I}\,\frac{\sigma_\epsilon}{\sigma_\eta}.
$$

When the first-stage actions equal the conjectures, each blockholder's expected trading profit $\mathbb E[x_i(\tilde v)(\tilde v - \tilde p)]$ in this equilibrium is $\sigma_\eta\sigma_\epsilon/(\sqrt I\,(I + 1))$. Whatever the first-stage actions, price informativeness $\mathbb E[d\tilde p/d\tilde v]$ in this equilibrium equals $I/(I + 1)$.

## Sources

- A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple Blockholders", *Review of Financial Studies* 24(7):2395–2428, 2011, [doi:10.1093/rfs/hhq145](https://doi.org/10.1093/rfs/hhq145), Propositions 1 and 2 (equations (2)–(6)) with proofs in the online appendix; locators refer to the authors’ manuscript marked as forthcoming in the journal.
