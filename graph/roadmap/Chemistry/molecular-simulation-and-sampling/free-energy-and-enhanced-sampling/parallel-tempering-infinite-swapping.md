# Infinite-Swapping Limit of Parallel Tempering

For two-temperature parallel tempering of overdamped Langevin dynamics, the large-deviation rate function of the empirical measure is non-decreasing in the swap rate, and as the swap rate tends to infinity the temperature-swapped process converges to the infinite-swapping diffusion.

Let $\mathbb{T}^d$ be the flat torus, $V\in C^\infty(\mathbb{T}^d)$, $0 < \tau_1 < \tau_2$ temperatures (units with $k_B=1$), and $\pi(x_1,x_2)\propto e^{-V(x_1)/\tau_1-V(x_2)/\tau_2}$ on $\mathbb{T}^d\times\mathbb{T}^d$. Write $\sigma(x_1,x_2)=(x_2,x_1)$ and $g=\min(1,\pi\circ\sigma/\pi)$. For swap rate $a\ge0$ the parallel tempering process has generator $\mathcal L_a=\mathcal L_0+a\mathcal L_1$ with

$$
\mathcal L_0\varphi=\sum_{i=1}^2\big(-\nabla V(x_i)\cdot\nabla_{x_i}\varphi+\tau_i\Delta_{x_i}\varphi\big),\qquad \mathcal L_1\varphi=g\,(\varphi\circ\sigma-\varphi);
$$

both parts are reversible with respect to $\pi$.

(a) The empirical measures $\frac1t\int_0^t\delta_{X_s}ds$ satisfy, as $t\to\infty$, a large deviation principle with rate function $I_a$, where for $\mu=\theta\pi$ with $\sqrt\theta\in H^1$

$$
I_a(\mu)=J_0(\mu)+aJ_1(\mu),\quad J_0(\mu)=\sum_{i=1}^2\tau_i\int|\nabla_{x_i}\sqrt\theta|^2d\pi,\quad J_1(\mu)=\frac12\int g\,\big(\sqrt{\theta\circ\sigma}-\sqrt\theta\big)^2d\pi,
$$

and $I_a(\mu)=+\infty$ for other $\mu$. Hence $a\mapsto I_a(\mu)$ is non-decreasing for every $\mu$, strictly increasing when $J_0(\mu) < \infty$ and $\theta\circ\sigma\neq\theta$ on a set of positive $\pi$-measure, and $\lim_{a\to\infty}I_a(\mu)=J_0(\mu)$ if $\theta\circ\sigma=\theta$ $\pi$-almost everywhere, $+\infty$ otherwise.

(b) Let $\rho=\pi/(\pi+\pi\circ\sigma)$ and $\bar\pi=(\pi+\pi\circ\sigma)/2$. As $a\to\infty$, the process in which temperatures rather than positions are exchanged converges in law on $C([0,T];\mathbb{T}^{2d})$, for every $T$ and fixed initial condition, to the infinite-swapping diffusion

$$
dY_i=-\nabla V(Y_i)\,dt+\sqrt{2\tau_i(Y)}\,dB_i,\qquad \tau_1(y)=\rho\tau_1+(1-\rho)\tau_2,\quad \tau_2(y)=\rho\tau_2+(1-\rho)\tau_1,
$$

which is reversible with respect to $\bar\pi$, and $\int\varphi\,d\pi=\int\big(\rho\,\varphi+(1-\rho)\,\varphi\circ\sigma\big)d\bar\pi$ for bounded measurable $\varphi$.

## Context

Replica exchange is the workhorse enhanced-sampling method for rugged energy landscapes in chemistry and biophysics; this theorem shows that attempting swaps more often never hurts sampling efficiency in the large-deviation sense and identifies the limiting dynamics that practical infinite-swapping schemes implement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reversibility of $\mathcal L_1$ follows from the symmetry of $g\pi$ under $\sigma$, and of $\mathcal L_0$ from the product form of $\pi$. The Donsker-Varadhan theory on the compact state space gives the large deviation principle, and for a reversible generator the rate function equals the Dirichlet form evaluated at $\sqrt{d\mu/d\pi}$; Dirichlet forms add over the two generators, giving $J_0+aJ_1$, and monotonicity and the limit follow since $g>0$ everywhere. For (b), the temperature assignment is a fast two-state jump process whose conditional equilibrium given $y$ puts mass $\rho(y)$ on the original assignment; averaging the diffusion coefficients by a stochastic averaging argument gives the limit, and a direct computation shows $\nabla_{y_i}(\tau_i(y)\bar\pi)=-\nabla V(y_i)\bar\pi$, which is reversibility. The prerequisites are the Donsker-Varadhan large deviation principle for Feller processes on compact spaces, Dirichlet form calculus, and averaging theorems for fast-slow Markov processes.

## Sources

- P. Dupuis, Y. Liu, N. Plattner, J. D. Doll, On the infinite swapping limit for parallel tempering, Multiscale Model. Simul. 10 (2012) 986-1022. [doi:10.1137/110853145](https://doi.org/10.1137/110853145)
- K. Hukushima, K. Nemoto, Exchange Monte Carlo method and application to spin glass simulations, J. Phys. Soc. Jpn. 65 (1996) 1604-1608. [doi:10.1143/JPSJ.65.1604](https://doi.org/10.1143/JPSJ.65.1604)
