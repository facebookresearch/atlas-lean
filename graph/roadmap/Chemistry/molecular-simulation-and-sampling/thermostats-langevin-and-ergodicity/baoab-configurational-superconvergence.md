# BAOAB Configurational Superconvergence in the High-Friction Limit

The BAOAB splitting of Langevin dynamics samples configurational averages with second-order error in the step size, and the leading error coefficient vanishes as the friction tends to infinity, where the limiting scheme is fourth-order accurate in the Langevin step.

Let $d \ge 1$, let $\mathbb{T}^d = (\mathbb{R}/L\mathbb{Z})^d$ with $L > 0$, let $V \in C^\infty(\mathbb{T}^d)$, $\beta > 0$, $\gamma > 0$, and let $\nu(dq) = Z^{-1} e^{-\beta V(q)}\, dq$ be the configurational Gibbs measure. For a step $h > 0$ and i.i.d. standard Gaussian vectors $R_n \in \mathbb{R}^d$, the BAOAB chain $(q_n, p_n) \in \mathbb{T}^d \times \mathbb{R}^d$ is

$$
\begin{aligned}
p_{n+1/2} &= p_n - \tfrac{h}{2}\nabla V(q_n), & q_{n+1/2} &= q_n + \tfrac{h}{2} p_{n+1/2}, \\
\hat p_{n} &= e^{-\gamma h} p_{n+1/2} + \sqrt{\beta^{-1}(1 - e^{-2\gamma h})}\, R_n, & q_{n+1} &= q_{n+1/2} + \tfrac{h}{2}\hat p_{n}, \\
p_{n+1} &= \hat p_{n} - \tfrac{h}{2}\nabla V(q_{n+1}) .
\end{aligned}
$$

Then:

1. For each $\gamma > 0$ there is $h_0 > 0$ such that for $0 < h < h_0$ the chain has a unique invariant probability measure $\mu_{h,\gamma}$, and there is a function $f_{2,\gamma}$ on $\mathbb{T}^d$ such that for every $\varphi \in C^\infty(\mathbb{T}^d)$,

    $$
    \int \varphi(q)\, \mu_{h,\gamma}(dq\, dp) = \int \varphi \, d\nu + h^2 \int \varphi\, f_{2,\gamma}\, d\nu + O(h^3) \quad (h \to 0).
    $$

2. For every $\varphi \in C^\infty(\mathbb{T}^d)$, $\lim_{\gamma\to\infty} \int \varphi\, f_{2,\gamma}\, d\nu = 0$.

3. Formally setting $\gamma = \infty$ gives the configurational recursion

$$
q_{n+1} = q_n - \frac{h^2}{2}\nabla V(q_n) + \frac{h}{2\sqrt{\beta}}\left(R_{n-1} + R_n\right),
$$

and for $h$ small its configurational invariant measure $\nu_h$ satisfies $\int \varphi\, d\nu_h = \int \varphi\, d\nu + O(h^4)$ for every $\varphi \in C^\infty(\mathbb{T}^d)$.

## Context

BAOAB is among the most widely used Langevin integrators in molecular simulation because its configurational sampling error is unusually small; it is exact for harmonic potentials. The high-friction statement explains why its configurational accuracy improves with friction, in contrast to other symmetric splittings such as OBABO.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the one-step Markov operator as a composition of the exact flows of the kick, drift and Ornstein-Uhlenbeck generators and expand it by the Baker-Campbell-Hausdorff formula to obtain the modified generator to order $h^2$. Ergodicity of the chain on $\mathbb{T}^d \times \mathbb{R}^d$ (via a Lyapunov function in $p$ and a minorization) gives the invariant measure, and the expansion of $\mu_{h,\gamma}$ follows by solving the adjoint equation $\mathcal{L}^* (f_{2,\gamma} e^{-\beta H}) = -\mathcal{L}_2^* e^{-\beta H}$ for the leading correction. Integrating the correction over $p$ and analyzing the $\gamma$ dependence of the solution shows that its configurational marginal tends to zero as $\gamma\to\infty$. For the limiting non-Markovian recursion one passes to the Markov chain on pairs $(q_n, R_n)$ and performs a weak backward error analysis with effective step $h^2/2$, showing the first-order term in that step vanishes. Prerequisites include weak backward error analysis for invariant measures, solvability of Poisson equations for hypoelliptic generators on $\mathbb{T}^d \times \mathbb{R}^d$, and geometric ergodicity of the discrete chains; the uniformity of the remainder in $\gamma$ is not asserted.

## Sources

- [B. Leimkuhler, C. Matthews, Rational construction of stochastic numerical methods for molecular sampling, Appl. Math. Res. Express 2013 (2013) 34-56](https://doi.org/10.1093/amrx/abs010)
- [B. Leimkuhler, C. Matthews, G. Stoltz, The computation of averages from equilibrium and nonequilibrium Langevin molecular dynamics, IMA J. Numer. Anal. 36 (2016) 13-79](https://doi.org/10.1093/imanum/dru056)
