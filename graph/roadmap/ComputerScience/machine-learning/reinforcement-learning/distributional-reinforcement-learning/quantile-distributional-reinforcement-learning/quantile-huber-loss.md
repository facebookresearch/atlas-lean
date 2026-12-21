# Quantile Huber loss

Let $\kappa > 0$. The Huber loss is

$$\mathcal{L}_\kappa(u) = \begin{cases} \tfrac12 u^2, & \text{if } |u| \le \kappa, \\ \kappa\bigl(|u| - \tfrac12 \kappa\bigr), & \text{otherwise}, \end{cases} \qquad (u \in \mathbb{R}),$$

and for a quantile $\tau \in [0, 1]$ the quantile Huber loss is its asymmetric variant

$$\rho^\kappa_\tau(u) = \bigl|\tau - \delta_{\{u < 0\}}\bigr| \, \frac{\mathcal{L}_\kappa(u)}{\kappa} \qquad (u \in \mathbb{R}),$$

where $\delta_{\{u < 0\}}$ is $1$ if $u < 0$ and $0$ otherwise, as in the [quantile regression loss](quantile-regression-loss.md).

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos (p. 2895).

The source's claims beyond the statement above. Dabney, Rowland, Bellemare and Munos (p. 2895).

## Depends on

- [Quantile regression loss](quantile-regression-loss.md)

## Proof depends on

None.

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: Equations (9) and (10) (p. 2895). The formula and the quotations follow these proceedings; arXiv:1710.10044v1 prints Equation (10) without the division by $\kappa$.
