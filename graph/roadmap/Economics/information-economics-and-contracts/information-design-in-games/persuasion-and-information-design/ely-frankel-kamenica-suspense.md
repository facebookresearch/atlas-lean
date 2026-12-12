# Ely–Frankel–Kamenica suspense and surprise

An audience that enjoys suspense is best served by revealing information gradually so that expected suspense is the same in every period, which characterizes the optimal conditional variances without uniquely determining the belief martingale.

**Setting.** A finite state set $\Omega$, prior $\mu_0$, and periods $t=0,\dots,T-1$; the state is fully revealed at $T$, so $\mu_T=\delta_\omega$. The designer chooses a belief martingale $(\mu_t)$. Suspense at $t$ is

$$
s_t=\mathbb E_t\sum_{\omega}\big(\mu_{t+1}(\omega)-\mu_t(\omega)\big)^2,
$$

and the audience's utility is $\mathbb E\sum_{t=0}^{T-1}u(s_t)$ with $u$ strictly increasing and strictly concave.

**Theorem (Ely, Frankel and Kamenica 2015).** A belief martingale is suspense-optimal iff, for every $t$, almost surely

$$
s_t=\frac{1}{T}\sum_\omega\mu_0(\omega)\big(1-\mu_0(\omega)\big),
$$

and such martingales exist.

**Remark.** By orthogonality of martingale increments, $\mathbb E\sum_ts_t=\sum_\omega\mu_0(\omega)(1-\mu_0(\omega))$ for every policy, so Jensen's inequality yields the bound. Surprise-optimal policies, which reward realized belief movements, are characterized separately in the same paper.

## Expansion

- Total expected suspense is fixed by the prior and full terminal revelation.
- Strict concavity of $u$ implies equalizing suspense across periods and histories is optimal and necessary.
- Construct a martingale with deterministic per-period variance by splitting each belief into nearby posteriors and a jump to certainty.

## Depends on

- [Dynamic information policy](dynamic-information-policy.md)

## Proof depends on

- [Dynamic information policy](dynamic-information-policy.md)

## Sources

- [Ely, J., Frankel, A. and Kamenica, E. (2015). Suspense and Surprise. Journal of Political Economy 123, 215–260](https://doi.org/10.1086/677350)
