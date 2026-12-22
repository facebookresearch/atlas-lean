# Trading equilibrium with several informed blockholders

In the [model of trading and intervention by multiple blockholders](blockholder-trading-and-intervention-model.md), take the first-stage actions as given, with conjectures $\hat a$ and $\hat b_i$ held by the market maker and blockholders. The trading stage has a unique linear equilibrium. It is symmetric, with

$$
x_i(\tilde v) = \gamma\Bigl(\tilde v - \varphi_a\log(1 + \hat a) - \varphi_b\log\bigl(1 + \textstyle\sum_i \hat b_i\bigr)\Bigr), \qquad
\tilde p = \varphi_a\log(1 + \hat a) + \varphi_b\log\bigl(1 + \textstyle\sum_i \hat b_i\bigr) + \lambda\tilde y,
$$

$$
\lambda = \frac{\sqrt I}{I + 1}\,\frac{\sigma_\eta}{\sigma_\epsilon}, \qquad \gamma = \frac{1}{\sqrt I}\,\frac{\sigma_\epsilon}{\sigma_\eta},
$$

and, when the first-stage actions equal the conjectures, each blockholder's expected trading profit $E[x_i(\tilde v)(\tilde v - \tilde p)]$ is $\sigma_\eta\sigma_\epsilon/(\sqrt I\,(I + 1))$. Price informativeness equals $I/(I + 1)$.

## Depends on

- [Trading and intervention by multiple blockholders](blockholder-trading-and-intervention-model.md)

## Proof depends on

- [Gaussian conditioning (Schur complement)](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md)

## Sources

- A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple Blockholders", *Review of Financial Studies* 24(7):2395–2428, 2011, [doi:10.1093/rfs/hhq145](https://doi.org/10.1093/rfs/hhq145), Propositions 1 and 2 (equations (2)–(6)) with proofs in the online appendix; locators refer to the authors’ manuscript marked as forthcoming in the journal.
