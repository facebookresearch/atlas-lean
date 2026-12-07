# Location of endemic prevalence for slow waning

This page asks where the prevalence of an endemic equilibrium of the staged waning-immunity model lies under the two booster schemes when immunity wanes slowly. It compares that prevalence with the root of an explicit scalar equation obtained with no waning.

**Model.** Split the susceptible class of an SIRS-type model into immunity stages $S_0, S_1, \dots, S_n$, from maximal immunity ($S_0$, entered at recovery or vaccination) to none ($S_n$, entered at birth), with transmission rates $0 \le \beta_0 \le \beta_1 \le \dots \le \beta_n$ and $\beta_0 < \beta_n$. $S_i$ is the fraction of the population in stage $i$ and $I$ the fraction of infectives. Immunity wanes stage by stage at rate $\delta$; infectives recover at rate $r$ straight into $S_0$; births and deaths occur at equal rate $\mu$; and a fraction $p_i \in [0,1]$ of stage $i$ is boosted at rate $\omega$ back into $S_0$ ($p_0 = 0$). With $\omega_i = p_i\omega$, $\delta_i = (1-p_i)\delta$ and the normalization $\sum_i S_i + I = 1$,

$$
\begin{aligned}
\dot S_0 &= \sum_{i=1}^n \omega_i S_i - \delta S_0 + rI - \beta_0 I S_0 - \mu S_0,\\
\dot S_i &= -\omega_i S_i + \delta_{i-1}S_{i-1} - \delta_i S_i - \beta_i I S_i - \mu S_i, \qquad 0 < i < n,\\
\dot S_n &= \mu - \omega_n S_n + \delta_{n-1}S_{n-1} - \beta_n I S_n - \mu S_n,\\
\dot I &= I\sum_{i=0}^n \beta_i S_i - (r+\mu) I .
\end{aligned}
$$

Here $\sum_{i=1}^n$ and $\sum_{i=0}^n$ denote sums over $i = 1, \dots, n$ and over $i = 0, \dots, n$, and $\sum_i$ is short for $\sum_{i=0}^n$. $\dot S_i$ and $\dot I$ are time derivatives. The feasible region is the set of states with every $S_i \ge 0$, $I \ge 0$ and $\sum_i S_i + I = 1$.

Two booster schemes are compared: (A) boosting any stages except the last ($p_n = 0$), and (B) boosting only the least-immune stage ($p_i = 0$ for $i < n$, $\omega_n > 0$).

An endemic equilibrium is an equilibrium with $I > 0$, and its prevalence $I^*$ is its value of $I$. Slow waning means $\delta \le \delta_0$, where $\delta_0$ is a positive threshold on the waning rate, which may depend on $n$, the $\beta_i$, $r$, $\mu$ and $\omega_n$. A number lies within $O(\sqrt\delta)$ of a number $y$ when it lies within $C\sqrt\delta$ of $y$ for a constant $C$ that does not depend on $\delta$. The letter $x$ denotes the unknown of the scalar equation below.

**Lemma.** Under scheme B (and scheme A, with $\omega_n = 0$), suppose $(\omega_n + \mu)(\mu + r) < \beta_0\omega_n + \beta_n\mu$ and $\delta \le \delta_0$, and consider an endemic equilibrium in the feasible region. Its prevalence $I^*$ lies within $O(\sqrt\delta)$ of the root in $[0,1]$ of
$$
1 + \frac{r}{\beta_0 x + \mu} - \frac{\beta_n}{\beta_n x + \mu + \omega_n} - \frac{\omega_n\beta_0}{(\beta_0 x + \mu)(\beta_n x + \mu + \omega_n)} = 0 .
$$

## Depends on

None.

## Proof depends on

None.

## Proof sketch

At $\delta = 0$ the equilibrium equations collapse to the displayed scalar equation in $x = I^*$, which has a unique root in $[0,1]$ under the stated inequality, and an implicit-function argument controls the $O(\sqrt\delta)$ displacement for small $\delta$.

## Sources

- Shoshana Elgart, "A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity", *Journal of Mathematical Biology* 87 (2023), 61, <https://doi.org/10.1007/s00285-023-01994-6>. Preprint version: arXiv:2109.05605 (2021), Section 3, Lemma 3.6, <https://doi.org/10.48550/arXiv.2109.05605>.
