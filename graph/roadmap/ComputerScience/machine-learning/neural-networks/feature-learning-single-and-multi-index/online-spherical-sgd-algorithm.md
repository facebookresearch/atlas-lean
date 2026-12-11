# Online spherical stochastic gradient descent

Online spherical stochastic gradient descent updates a unit parameter vector $\theta_t \in \mathbb{S}^{d-1}$ using one fresh sample per step along the Riemannian tangent gradient with scaled step size $\delta / d$ followed by radial renormalization back onto the sphere.

Let $d \ge 2$, let $\theta_0 \in \mathbb{S}^{d-1}$ be an initial point (typically drawn from the uniform measure on $\mathbb{S}^{d-1}$ or its upper half-sphere $\mu_d$ where $\langle \theta_0, \theta^* \rangle > 0$), let $\ell(\theta; x, y)$ be a differentiable per-sample loss, and let $\delta > 0$ be the rescaled step-size parameter so that the per-step gradient multiplier is $\eta = \delta / d$ (Ben Arous–Gheissari–Jagannath Section 1.2, Equation (1.2), where dimension is written $N$ and step size $\delta / N$). Denote the spherical tangent gradient by

$$
\nabla_{\mathbb{S}^{d-1}} \ell(\theta; x, y) = (I_d - \theta \theta^\top) \nabla_\theta \ell(\theta; x, y).
$$

Given an i.i.d. stream $(x_1, y_1), (x_2, y_2), \dots$, **online (one-pass) spherical stochastic gradient descent** generates iterates $(\theta_t)_{t \ge 0} \subset \mathbb{S}^{d-1}$ by

$$
\tilde{\theta}_{t+1} = \theta_t - \frac{\delta}{d} \, \nabla_{\mathbb{S}^{d-1}} \ell(\theta_t; x_{t+1}, y_{t+1}), \qquad \theta_{t+1} = \frac{\tilde{\theta}_{t+1}}{\|\tilde{\theta}_{t+1}\|_2}.
$$

Because each step uses a fresh sample independent of $\mathcal{F}_t = \sigma(\theta_0, (x_1, y_1), \dots, (x_t, y_t))$, the trajectory $(\theta_t)_{t \ge 0}$ is a Markov chain on $\mathbb{S}^{d-1}$ whose iteration count $M = \alpha d$ equals its sample size.

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Spherical population risk and correlation expansion for single-index models](spherical-population-risk-correlation-expansion.md)

## Proof depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Section 1.2, Equation (1.2). <https://jmlr.org/papers/v22/20-1288.html>
