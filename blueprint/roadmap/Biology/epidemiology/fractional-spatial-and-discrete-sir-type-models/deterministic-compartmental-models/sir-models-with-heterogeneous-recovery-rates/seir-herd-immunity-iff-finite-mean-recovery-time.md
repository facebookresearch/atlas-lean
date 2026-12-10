# SEIR herd immunity iff finite mean recovery time

This page concerns an SEIR epidemic, with a latent exposed stage, in a population whose individuals carry a trait that sets their recovery rate, their rate of leaving the exposed stage and their contact rates. It asks which property of the recovery rates decides whether the epidemic stops before it infects everyone.

**Model.** Let $(\Omega, dx)$ be a probability space of individual traits, and write $\mathbb{E}[f] = \int_\Omega f(x)\,dx$ for the average of a function $f$ of the trait. Individuals with trait $x$ recover at rate $\gamma(x) \ge 0$, leave the exposed class $E$ (infected but not yet infectious) at rate $\alpha(x)$, and a susceptible with trait $x$ is infected by infectives with trait $y$ at rate $\beta(x,y)$. With $S(t,x), E(t,x), I(t,x), R(t,x)$ the probabilities that an individual of trait $x$ is susceptible, exposed, infectious or recovered at time $t$,

$$
\partial_t S(t,x) = -S(t,x)\int_\Omega \beta(x,y)I(t,y)\,dy, \quad
\partial_t E(t,x) = S(t,x)\int_\Omega \beta(x,y)I(t,y)\,dy - \alpha(x)E(t,x),
$$

$$
\partial_t I(t,x) = \alpha(x)E(t,x) - \gamma(x)I(t,x), \quad
\partial_t R(t,x) = \gamma(x)I(t,x),
$$

and population averages $S(t) = \int_\Omega S(t,x)\,dx$, $E(t) = \int_\Omega E(t,x)\,dx$, $I(t) = \int_\Omega I(t,x)\,dx$, $R(t) = \int_\Omega R(t,x)\,dx$. Assume that there are constants $\beta_{\min}, \beta_{\max}$ with $0 < \beta_{\min} \le \beta(x,y) \le \beta_{\max} < \infty$. The model has the *herd immunity property* if $S(\infty) = \lim_{t\to\infty}S(t) > 0$, i.e. the epidemic burns out before infecting everyone. The mean recovery time is $\mathbb{E}\left[\frac{1}{\gamma(x)}\right] = \int_\Omega \frac{dx}{\gamma(x)}$ (with $1/\gamma = +\infty$ where $\gamma = 0$).

**Theorem.** The same equivalence holds for the heterogeneous SEIR model, with an exposed class $E$ leaving at trait-dependent rate $\alpha(x)$, $0 < \alpha_{\min} \le \alpha(x) \le \alpha_{\max} < \infty$, under $R(0) = 0$, $E(0) + I(0) > 0$ and $S(0) > 0$: as for the heterogeneous SIR model, the SEIR model has the herd immunity property if and only if the mean recovery time is finite, $\mathbb{E}\left[\frac{1}{\gamma(x)}\right] < \infty$.

## Depends on

- [Final-size equation (Kermack–McKendrick 1927)](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)
- [SIR herd immunity iff finite mean recovery time](sir-herd-immunity-iff-finite-mean-recovery-time.md)

## Proof depends on

- [Final-size equation (Kermack–McKendrick 1927)](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)
- [SIR herd immunity iff finite mean recovery time](sir-herd-immunity-iff-finite-mean-recovery-time.md)

## Proof sketch

Since $\partial_t R(t,y) = \gamma(y)I(t,y)$ also holds here, $I(t,y) = \gamma(y)^{-1}\partial_t R(t,y)$ and integrating $\partial_t\ln S(t,x)$ gives the heterogeneous final-size identity

$$
S(t,x) = S(0,x)\exp\left\{-\int_\Omega \frac{\beta(x,y)}{\gamma(y)}\bigl(R(t,y) - R(0,y)\bigr)\,dy\right\},
$$

so if $\mathbb{E}[1/\gamma] < \infty$, then $R \le 1$ gives $S(\infty) \ge S(0)\exp(-\beta_{\max}\mathbb{E}[1/\gamma]) > 0$. The converse is analogous to the SIR case, with the bounded exposed-period rates $\alpha$ ensuring that all infected mass eventually passes through $I$.

## Sources

- Gabriel Turinici, "The impact of recovery rate heterogeneity in achieving herd immunity", *Bollettino dell'Unione Matematica Italiana* 18 (2025), 1171–1179, <https://doi.org/10.1007/s40574-025-00471-w>. Preprint version: arXiv:2411.13130v2 (2025), Proposition 5, <https://doi.org/10.48550/arXiv.2411.13130>.
