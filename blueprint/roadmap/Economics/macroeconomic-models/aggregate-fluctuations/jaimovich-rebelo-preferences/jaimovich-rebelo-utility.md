# Jaimovich–Rebelo utility

Given parameters $0 < \beta < 1$, $\theta > 1$, $\psi > 0$, $\sigma > 0$ and $\gamma \in [0, 1]$, and an initial $X_{-1} > 0$, the
*Jaimovich–Rebelo utility* of consumption and hours sequences $(C_t, N_t)_{t\ge0}$ with $C_t > 0$, $N_t \ge 0$ and $C_t - \psi N_t^\theta X_t > 0$ is

$$u = \mathbb{E}_0\sum_{t=0}^\infty\beta^t\,\frac{(C_t - \psi N_t^\theta X_t)^{1-\sigma} - 1}{1 - \sigma},\qquad X_t = C_t^{\gamma}X_{t-1}^{1-\gamma},$$

where agents internalize the dynamics of $X_t$, so preferences are not time-separable in consumption and hours. For $\sigma = 1$ the period
term is read as its limit $\log(C_t - \psi N_t^\theta X_t)$; the period utility is then the [CRRA utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md)
with parameter $\sigma$ of $C_t - \psi N_t^\theta X_t$, up to the additive constant $-1/(1 - \sigma)$ when $\sigma \ne 1$.

## Depends on

- [CRRA (isoelastic) utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

None.

## Sources

- N. Jaimovich and S. Rebelo, "Can news about the future drive the business cycle?", *American Economic Review* 99(4):1097–1118, 2009, <https://doi.org/10.1257/aer.99.4.1097>, Section I, equations (1)–(2) and the parameter restrictions after them.
