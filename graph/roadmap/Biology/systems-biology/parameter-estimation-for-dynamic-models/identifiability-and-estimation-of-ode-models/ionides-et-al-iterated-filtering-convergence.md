# Ionides-Bhadra-Atchade-King theorem: filtering means of a randomly perturbed parameter approximate the score of the likelihood

If the parameters of a partially observed Markov model receive a small initial perturbation and a much smaller random-walk perturbation and are filtered with the latent states, the weighted sum of increments of their filtering means converges to the score of the log-likelihood.

Let a partially observed Markov process model with parameter $\theta$ in an open set of $\mathbb R^p$ have initial latent density $\mu(x_0;\theta)$, transition densities $f_n(x_n\mid x_{n-1};\theta)$ and measurement densities $g_n(y_n\mid x_n;\theta)$, data $y_{1:N}$ and log-likelihood $\ell(\theta)$. In the perturbed model the parameter is a process with $\Theta_0=\theta+\tau Z_0$ and $\Theta_n=\Theta_{n-1}+\sigma Z_n$, where $X_0$ has density $\mu(\cdot;\Theta_0)$, $X_n$ given $X_{n-1}$ has density $f_n(\cdot\mid X_{n-1};\Theta_{n-1})$, and $Y_n$ given $X_n$ has density $g_n(\cdot\mid X_n;\Theta_n)$. Assume, as in the source: (A1) these densities are positive and bounded; (A2) $\mu$, $f_n$ and $g_n$ are twice continuously differentiable in the parameter, with first and second derivatives bounded by integrable functions uniformly for parameters near $\theta$; (A3) the perturbation density $\kappa$ of the independent $Z_0,\dots,Z_N$ is twice continuously differentiable with integrable second derivatives; (A4) there is a radius $C_2>0$ with $\kappa(z)>0$ for every $\|z\|<C_2$ and $\kappa(z)=0$ for $\|z\|\ge C_2$, and $\kappa$ has mean zero and positive definite covariance $\Psi$. Let $\tau>0$ and $\sigma=\sigma(\tau)>0$ with $\sigma/\tau\to0$ as $\tau\to0$, let $\bar\theta_n=\mathbb E[\Theta_n\mid y_{1:n}]$ with $\bar\theta_0=\theta$, and $V_n=\mathrm{Var}(\Theta_n\mid y_{1:n-1})$, which is positive definite since it is at least $\sigma^2\Psi$.

**Theorem (Ionides, Bhadra, Atchade and King, 2011).** Under the hypotheses above, as $\tau\to0$ with $\sigma/\tau\to0$:

$$
\sum_{n=1}^{N}V_n^{-1}\bigl(\bar\theta_n-\bar\theta_{n-1}\bigr)\ \longrightarrow\ \nabla\ell(\theta).
$$

A uniform density on a ball satisfies (A4) but not (A3), and a mixture of two disjoint symmetric bumps satisfies (A3) but not (A4); a radial bump such as $\kappa(z)\propto\exp\bigl(-1/(C_2^2-\|z\|^2)\bigr)$ for $\|z\|<C_2$, and $0$ otherwise, is positive throughout the open ball and satisfies both. The separation of scales is essential, as an illustration outside these hypotheses shows: in the scalar Gaussian model $X_0\sim N(\Theta_0,1)$, $X_1\sim N(X_0,1)$, $Y_1\sim N(X_1,1)$ with Gaussian perturbations and $\sigma/\tau$ fixed equal to $1/c$, the left side tends to $c^2/(c^2+1)$ times the score $(y_1-\theta)/3$. The proof expands the conditional log-densities to second order in the perturbation. The identity is the basis of iterated filtering, which replaces exact filtering means by particle-filter estimates; the source's convergence theorem for the iterates requires further schedules and is not stated here.

## Depends on

None.

## Proof depends on

- [Taylor's theorem with little-o remainder in several variables](../../../../Analysis/real-functions/multivariable-calculus/taylor-is-little-o-multivariable.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Partially observed Markov process models and the perturbed model with random-walk parameters.
2. Taylor expansion of conditional densities in the perturbation and posterior moments of small perturbations.
3. Telescoping of filtering-mean increments into the sum of conditional score contributions.
4. Use as a stochastic approximation of the score in iterated filtering.

## Sources

- [E. L. Ionides, A. Bhadra, Y. Atchade and A. King, *Iterated filtering*, Annals of Statistics 39(3) (2011), 1776-1802.](https://doi.org/10.1214/11-AOS886)
