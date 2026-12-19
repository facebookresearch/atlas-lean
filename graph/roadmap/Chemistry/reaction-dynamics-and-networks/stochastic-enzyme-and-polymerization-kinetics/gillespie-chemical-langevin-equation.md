# Gillespie Chemical Langevin Equation Derivation

When every reaction channel fires many times over a leap during which its propensity barely changes, the Poisson increments of the chemical master equation become Gaussian and the molecule counts obey an Itô SDE, the chemical Langevin equation, whose zero-noise limit is the rate equation.

Let a well-mixed system have $d$ species with state $X(t) \in \mathbb{R}^d$ and $M$ reaction channels with state-change vectors $\nu_1, \dots, \nu_M \in \mathbb{Z}^d$ and propensity functions $a_j : \mathbb{R}^d \to [0,\infty)$. The jump process of the chemical master equation satisfies, for a leap $\tau > 0$ over which the propensities are frozen at $x = X(t)$ (leap condition I), the exact identity in law

$$
X(t+\tau) - X(t) = \sum_{j=1}^{M} \nu_j \, P_j\bigl(a_j(x)\tau\bigr),
$$

where $P_j(\mu)$ are independent Poisson random variables with means $\mu$. The theorem consists of three statements.

(i) Gaussian increments (leap condition II). For each $j$ with $a_j(x) > 0$, the standardized count $(P_j(a_j(x)\tau) - a_j(x)\tau)/\sqrt{a_j(x)\tau}$ converges in distribution to a standard normal variable as $a_j(x)\tau \to \infty$. Replacing each $P_j$ by $a_j(x)\tau + \sqrt{a_j(x)\tau}\,N_j$ with independent standard normals $N_j$ and passing to infinitesimal $\tau$ gives the chemical Langevin equation

$$
dX(t) = \sum_{j=1}^{M} \nu_j\, a_j(X(t))\, dt + \sum_{j=1}^{M} \nu_j \sqrt{a_j(X(t))}\, dW_j(t),
$$

with independent standard Brownian motions $W_1, \dots, W_M$.

(ii) Kramers–Moyal agreement. Whenever the functions $a_j$ and $\sqrt{a_j}$ are locally Lipschitz on an open set $D \subseteq \mathbb{R}^d$ on which every $a_j$ is nonnegative, the chemical Langevin equation has a unique strong solution up to its exit time from $D$, and its transition density solves the Fokker–Planck equation

$$
\partial_t p = -\sum_{i=1}^{d} \partial_{x_i}\bigl(A_i(x)\, p\bigr) + \frac{1}{2} \sum_{i,k=1}^{d} \partial_{x_i}\partial_{x_k}\bigl(B_{ik}(x)\, p\bigr), \qquad A(x) = \sum_{j=1}^{M} \nu_j a_j(x), \quad B(x) = \sum_{j=1}^{M} a_j(x)\, \nu_j \nu_j^{\top},
$$

which is exactly the truncation after second order of the Kramers–Moyal expansion of the chemical master equation $\partial_t p(x) = \sum_j [a_j(x - \nu_j)p(x - \nu_j) - a_j(x)p(x)]$.

(iii) Zero-noise limit. Suppose the propensities have the volume scaling $a_j(x) = \Omega\, \alpha_j(x/\Omega)$ with system size $\Omega > 0$, where each $\alpha_j : \mathbb{R}^d \to [0,\infty)$ is bounded and both $\alpha_j$ and $\sqrt{\alpha_j}$ are globally Lipschitz. Let $C_\Omega = X/\Omega$ solve the chemical Langevin equation with $C_\Omega(0) = c_0$ and let $c$ solve the reaction-rate equation $\dot c = \sum_j \nu_j \alpha_j(c)$, $c(0) = c_0$. Then for every $T > 0$ there is a constant $K_T < \infty$, independent of $\Omega$, with

$$
\mathbb{E}\Bigl[\sup_{0 \le t \le T} \lvert C_\Omega(t) - c(t) \rvert^2\Bigr] \le \frac{K_T}{\Omega},
$$

so $C_\Omega \to c$ uniformly on $[0,T]$ in mean square as $\Omega \to \infty$.

## Context

The chemical Langevin equation is the standard continuous-state bridge between the discrete stochastic description of reaction kinetics and deterministic mass-action kinetics. It underlies the linear-noise and diffusion approximations used throughout systems chemistry and biology.

## Depends on

None.

## Proof depends on

None.

## Expansion

Statement (i) is the central limit theorem for Poisson variables, proved from the characteristic function $\exp(\mu(e^{is} - 1))$ after centering and scaling. Statement (ii) follows by applying Itô's formula to a test function, identifying the generator $\sum_i A_i \partial_i + \frac12 \sum_{i,k} B_{ik}\partial_i\partial_k$, and comparing with the Taylor expansion of the master-equation shift operator truncated at second order. Statement (iii) is a Gronwall estimate: subtract the integral equations, bound the drift difference by the Lipschitz constant, and bound the martingale term, whose quadratic variation carries the factor $1/\Omega$, by Doob's or the Burkholder–Davis–Gundy inequality. Needed prerequisites are strong existence and uniqueness for Itô SDEs with locally Lipschitz coefficients up to an exit time, Itô's formula, the backward and forward Kolmogorov equations for diffusions, and the Poisson central limit theorem. The passage from the leap conditions to the SDE in (i) is a modelling step, so the rigorous content is carried by (ii) and (iii) together with the limit in (i).

## Sources

- D. T. Gillespie, The chemical Langevin equation, J. Chem. Phys. 113 (2000) 297–306. [doi:10.1063/1.481811](https://doi.org/10.1063/1.481811)
