# SIR herd immunity iff finite mean recovery time

This page concerns an SIR epidemic in a population whose individuals carry a trait that sets their recovery rate and their contact rates. It asks which property of the distribution of recovery rates decides whether the epidemic stops before it infects everyone.

**Model.** Let $(\Omega, dx)$ be a probability space of individual traits, and write $\mathbb{E}[f] = \int_\Omega f(x)\,dx$ for the average of a function $f$ of the trait. Individuals with trait $x$ recover at rate $\gamma(x) \ge 0$, and a susceptible with trait $x$ is infected by infectives with trait $y$ at rate $\beta(x,y)$. With $S(t,x), I(t,x), R(t,x)$ the probabilities that an individual of trait $x$ is susceptible, infectious or recovered at time $t$,

$$
\partial_t S(t,x) = -S(t,x)\int_\Omega \beta(x,y)I(t,y)\,dy, \quad
\partial_t I(t,x) = S(t,x)\int_\Omega \beta(x,y)I(t,y)\,dy - \gamma(x)I(t,x), \quad
\partial_t R(t,x) = \gamma(x)I(t,x),
$$

and population averages $S(t) = \int_\Omega S(t,x)\,dx$, $I(t) = \int_\Omega I(t,x)\,dx$, $R(t) = \int_\Omega R(t,x)\,dx$. Assume that there are constants $\beta_{\min}, \beta_{\max}$ with $0 < \beta_{\min} \le \beta(x,y) \le \beta_{\max} < \infty$, and that $R(0) = 0$, $I(0) > 0$ and $S(0) > 0$. The model has the *herd immunity property* if $S(\infty) = \lim_{t\to\infty}S(t) > 0$, i.e. the epidemic burns out before infecting everyone.

**Theorem.** The heterogeneous SIR model has the herd immunity property if and only if the mean recovery time is finite, that is $\mathbb{E}\left[\frac{1}{\gamma(x)}\right] = \int_\Omega \frac{dx}{\gamma(x)} < \infty$ (with $1/\gamma = +\infty$ where $\gamma = 0$).

In particular the mean recovery *rate* $\mathbb{E}[\gamma]$ does not decide herd immunity. With $\beta = 1/4$ and $\mathbb{E}[\gamma] = 1/6$ in each case: constant $\gamma = 1/6$ leaves $S(\infty) \approx 0.42$; a two-group population with $\gamma \in \{0, 1/3\}$ equally likely, or $\gamma(x) = x/3$ on $\Omega = [0,1]$ (where $\mathbb{E}[1/\gamma] = \infty$), infects everyone, $S(\infty) = 0$; while $\gamma(x) = \sqrt x/4$ (where $\mathbb{E}[1/\gamma] = 8$) restores herd immunity.

## Depends on

- [Final-size equation (Kermack–McKendrick 1927)](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Proof depends on

- [Final-size equation (Kermack–McKendrick 1927)](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Proof sketch

Since $I(t,y) = \gamma(y)^{-1}\partial_t R(t,y)$, integrating $\partial_t\ln S(t,x)$ gives the heterogeneous final-size identity

$$
S(t,x) = S(0,x)\exp\left\{-\int_\Omega \frac{\beta(x,y)}{\gamma(y)}\bigl(R(t,y) - R(0,y)\bigr)\,dy\right\}.
$$

If $\mathbb{E}[1/\gamma] < \infty$, then $R \le 1$ gives $S(\infty) \ge S(0)\exp(-\beta_{\max}\mathbb{E}[1/\gamma]) > 0$. Conversely, if $\gamma = 0$ on a set $Z$ of positive measure, infectives in $Z$ never recover, $I_Z(t) = \int_Z I(t,y)\,dy$ obeys a logistic-type lower bound and tends to $P(Z) = \int_Z dx > 0$, so $I_Z(t) \ge \varepsilon$ for $t \ge t_\varepsilon$ and every $S(t,x)$ decays exponentially (the source's proof of Proposition 3, after its (21), writes the limit as $1$; since $I_Z \le P(Z)$, it is $P(Z)$) and $S(\infty) = 0$. If $\gamma > 0$ a.e., the early phase with $I(t) \ge I(0)/2$ forces $S(\infty,x) \le C < 1$ for a constant $C$ independent of $x$, and since $I(t,x) \to 0$ this gives $R(\infty,y) \ge 1 - C$; inserting this into the final-size identity yields $S(\infty) \le S(0)\exp(-\beta_{\min}(1-C)\mathbb{E}[1/\gamma])$, which is $0$ when $\mathbb{E}[1/\gamma] = \infty$.

## Sources

- Gabriel Turinici, "The impact of recovery rate heterogeneity in achieving herd immunity", *Bollettino dell'Unione Matematica Italiana* 18 (2025), 1171–1179, <https://doi.org/10.1007/s40574-025-00471-w>. Preprint version: arXiv:2411.13130v2 (2025), Proposition 3, <https://doi.org/10.48550/arXiv.2411.13130>.
