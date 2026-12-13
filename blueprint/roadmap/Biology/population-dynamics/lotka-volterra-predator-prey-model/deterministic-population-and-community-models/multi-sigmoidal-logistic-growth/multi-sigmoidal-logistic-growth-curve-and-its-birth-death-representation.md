# Multi-sigmoidal logistic growth curve and its birth–death representation

**Curve.** Let $Q_\beta(t) = \sum_{i=1}^p \beta_it^i$ with $p \ge 1$ and $\beta_p > 0$, $P_\beta = Q_\beta'$, $\eta > 0$ and $\theta = (\eta, \beta)$. The multi-sigmoidal logistic model is

$$\frac{d}{dt}l_m(t) = h_\theta(t)\,l_m(t), \qquad h_\theta(t) = \frac{P_\beta(t)e^{-Q_\beta(t)}}{\eta + e^{-Q_\beta(t)}}, \qquad l_m(t_0) = l_0 > 0 .$$

Its solution is

$$l_m(t) = l_0\,\frac{\eta + e^{-Q_\beta(t_0)}}{\eta + e^{-Q_\beta(t)}}:$$

it is positive, solves the equation for every real $t$ and takes the value $l_0$ at $t_0$, and every differentiable function with these two properties equals it. As $t\to\infty$, $l_m(t) \to l_\infty = l_0\big(\eta + e^{-Q_\beta(t_0)}\big)/\eta$. For $p = 1$, $l_m(t) = l_\infty\,\sigma(\beta_1 t + \ln\eta)$, where $\sigma(x) = 1/(1+e^{-x})$ is the logistic function.

**Birth–death representation.** Let $N(t)$ be a time-inhomogeneous linear birth–death process on $\mathbb N_0$ with rates $b_n(t) = n\lambda(t)$, $d_n(t) = n\mu(t)$, with $\lambda, \mu$ positive and locally integrable on $[0,\infty)$. Fix an initial state $n_0 \ge 1$, and assume that its conditional mean $E(t) = \mathbb E[N(t) \mid N(0) = n_0]$ satisfies $E'(t) = \xi(t)E(t)$ for $t \ge 0$ (a right derivative at $t = 0$), with net growth rate $\xi = \lambda - \mu$. Then $E(0) = n_0$.

**Proposition.** Started from $n_0 \ge 1$, the process has conditional mean of multi-sigmoidal logistic type, $E(t) = l_m(t)$ for all $t \ge 0$ with $t_0 = 0$ and $l_0 = n_0$, if and only if its net growth rate equals $h_\theta$:

$$\xi(t) = \lambda(t) - \mu(t) = h_\theta(t), \qquad t \ge 0 .$$

Any split of $h_\theta$ into positive, locally integrable birth and death rates yields such a process.

## Sources

- Antonio Di Crescenzo, Paola Paraggio, Patricia Román-Román and Francisco Torres-Ruiz, "Applications of the multi-sigmoidal deterministic and stochastic logistic models for plant dynamics", *Applied Mathematical Modelling* 92 (2021), 884–904, <https://doi.org/10.1016/j.apm.2020.11.046>. Preprint version: arXiv:2401.15727 (2024), multi-sigmoidal logistic equation, birth–death process with linear rates and the proposition characterizing its mean, <https://doi.org/10.48550/arXiv.2401.15727>.
