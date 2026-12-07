# Spherical self-attention interaction energy

The interaction energy $\mathcal{E}_\beta(\mu)$ averages the exponential similarity kernel $e^{\beta\langle x, y\rangle}$ over pairs of tokens on $\mathbb{S}^{d-1}$ and serves as the Lyapunov functional of unnormalized self-attention.

Let $d \ge 2$ and let $\mathcal{P}(\mathbb{S}^{d-1})$ denote the space of Borel probability measures on the unit sphere $\mathbb{S}^{d-1}$. For inverse temperature $\beta > 0$, the **spherical self-attention interaction energy** is the functional $\mathcal{E}_\beta : \mathcal{P}(\mathbb{S}^{d-1}) \to \mathbb{R}$ defined by

$$
\mathcal{E}_\beta(\mu) = \frac{1}{2\beta} \iint_{\mathbb{S}^{d-1} \times \mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, d\mu(x)\, d\mu(y).
$$

For $\beta = 0$, taking the shifted limit $\lim_{\beta \downarrow 0} \bigl(\mathcal{E}_\beta(\mu) - \frac{1}{2\beta}\bigr)$ yields the quadratic alignment energy

$$
\mathcal{E}_0(\mu) = \frac{1}{2} \iint_{\mathbb{S}^{d-1} \times \mathbb{S}^{d-1}} \langle x, y \rangle\, d\mu(x)\, d\mu(y) = \frac{1}{2} \left\|\int_{\mathbb{S}^{d-1}} x\, d\mu(x)\right\|_2^2.
$$

For an empirical measure $\mu = \frac{1}{n} \sum_{i=1}^{n} \delta_{x_i}$ of $n \ge 1$ unit tokens $x_1, \dots, x_n \in \mathbb{S}^{d-1}$, the finite-particle interaction energy is $E_\beta(x_1, \dots, x_n) = \mathcal{E}_\beta\bigl(\frac{1}{n}\sum_{i=1}^n \delta_{x_i}\bigr)$, which is maximized on $(\mathbb{S}^{d-1})^n$ precisely at consensus configurations $x_1 = \cdots = x_n$, where $E_\beta = \frac{e^\beta}{2\beta}$ for $\beta > 0$ and $E_0 = \frac{1}{2}$ for $\beta = 0$.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 3.1 (interaction energy functional). <https://doi.org/10.1090/bull/1863>
