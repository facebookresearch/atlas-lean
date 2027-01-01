# Borjas positive and negative selection of migrants

In the Roy framework with jointly normal log earnings, and a correlation of skills above the ratio of the smaller to the larger standard deviation, migrants are positively selected when the destination has more earnings dispersion and negatively selected when the origin has.

**Setting.** Log earnings are $w_0=\mu_0+\varepsilon_0$ in the origin and $w_1=\mu_1+\varepsilon_1$ in the destination, with $(\varepsilon_0,\varepsilon_1)$ bivariate normal, mean zero, variances $\sigma_0^{2},\sigma_1^{2}>0$ and correlation $\rho$, with $\sigma_v^{2}=\operatorname{Var}(\varepsilon_1-\varepsilon_0)>0$. Migration costs a constant time-equivalent $\pi$, and a person migrates iff $I=\mu_1-\mu_0-\pi+\varepsilon_1-\varepsilon_0>0$. Let $z=-(\mu_1-\mu_0-\pi)/\sigma_v$ and $\lambda=\phi(z)/(1-\Phi(z))>0$.

**Theorem (Borjas 1987).** The selection terms are

$$
Q_0=\mathbb{E}[\varepsilon_0\mid I>0]=\frac{\sigma_0\sigma_1}{\sigma_v}\left(\rho-\frac{\sigma_0}{\sigma_1}\right)\lambda,\qquad Q_1=\mathbb{E}[\varepsilon_1\mid I>0]=\frac{\sigma_0\sigma_1}{\sigma_v}\left(\frac{\sigma_1}{\sigma_0}-\rho\right)\lambda.
$$

Hence migrants are positively selected ($Q_0>0$, $Q_1>0$) iff $\rho>\sigma_0/\sigma_1$ and $\sigma_1>\sigma_0$; negatively selected ($Q_0<0$, $Q_1<0$) iff $\rho>\sigma_1/\sigma_0$ and $\sigma_0>\sigma_1$; and refugee-sorted ($Q_0<0<Q_1$) iff $\rho<\min\{\sigma_0/\sigma_1,\sigma_1/\sigma_0\}$.

## Depends on

- [Roy model of self-selection and earnings](roy-model-self-selection.md)

## Proof depends on

- [Roy model of self-selection and earnings](roy-model-self-selection.md)

## Sources

- Borjas (1987), Self-selection and the earnings of immigrants, American Economic Review 77, 531-553.
- [Borjas, Self-Selection and the Earnings of Immigrants, NBER working paper version (1987)](https://doi.org/10.3386/w2248)
