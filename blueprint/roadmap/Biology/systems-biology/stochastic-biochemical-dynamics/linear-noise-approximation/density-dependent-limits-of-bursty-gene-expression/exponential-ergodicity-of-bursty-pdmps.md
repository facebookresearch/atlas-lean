# Exponential ergodicity of bursty PDMPs

This page concerns piecewise-deterministic Markov processes on the positive orthant that follow a deterministic drift between random bursts. It asks when such a process has a unique stationary law and how fast its distribution approaches that law.

**Setting.** Let $d \ge 1$. Let $F : \mathbb{R}_+^d \to \mathbb{R}^d$ be a Lipschitz vector field, the drift, whose flow keeps $\mathbb{R}_+^d$ invariant. For $i = 1, \dots, N$, let $c_i : \mathbb{R}_+^d \to \mathbb{R}_+$ be Lipschitz burst rates with Lipschitz constants $L_{c_i}$, and let the burst kernels $\mu_i$ be Borel probability measures on $\mathbb{R}_+^d \setminus \{0\}$ with finite mean. The $d$-dimensional PDMP $X$ follows $\dot x = F(x)$ between jumps. With $c = \sum_i c_i$, jumps occur at rate $c(X(t))$, and each jump adds a vector drawn from $\sum_i \frac{c_i}{c}\,\mu_i$, evaluated at the state just before the jump. Equivalently, $X$ has generator $\mathcal A f(x) = \langle F(x), \nabla f(x)\rangle + \sum_i c_i(x)\int \big[f(x+y) - f(x)\big]\,\mu_i(dy)$.

Here $\langle\cdot,\cdot\rangle$ is the standard inner product on $\mathbb{R}^d$, $|\cdot|$ is the Euclidean norm, and $r > 0$ is a constant. The law of $X(t)$ is $\pi_t$. A stationary law is a probability law $\pi$ such that $\pi_0 = \pi$ gives $\pi_t = \pi$ for all $t \ge 0$. For probability measures $\nu_1, \nu_2$ on $\mathbb{R}_+^d$ with finite means, the ($L^1$-)Wasserstein distance is $W(\nu_1,\nu_2) = \inf_\gamma \int |x-y|\,d\gamma(x,y)$. The infimum runs over Borel probability measures $\gamma$ on $\mathbb{R}_+^d \times \mathbb{R}_+^d$ with marginals $\nu_1$ and $\nu_2$.

**Theorem.** For a $d$-dimensional PDMP with drift $F$ and burst kernels $\mu_i$ at rates $c_i(x)$, if $\langle F(x) - F(y), x - y\rangle \le -r|x-y|^2$ with $r > \sum_i L_{c_i}\int|x|\mu_i(dx)$, there is a unique stationary law $\pi$ with finite mean, and $W(\pi_t, \pi) \le W(\pi_0,\pi)\,e^{-\tilde r t}$ in Wasserstein distance, $\tilde r = r - \sum_i L_{c_i}\int|x|\,\mu_i(dx) > 0$.

## Expansion

Coupling two copies with the same jump times and contracting drift gives the Wasserstein bound; the Lipschitz feedback term must not overcome the decay rate.

The source's Theorem 3.4 prints $\int x\,\mu_i(dx)$ in $\tilde r$, which is a vector when $d>1$; the norm is meant, as in its hypothesis $r>\sum_i L_{c_i}\int|x|\,\mu_i(dx)$.

## Sources

- Xian Chen and Chen Jia, "Limit theorems for generalized density-dependent Markov chains and bursty stochastic gene regulatory networks", Journal of Mathematical Biology 80 (2020), 959–994, <https://doi.org/10.1007/s00285-019-01445-1>; numbering as in arXiv:1909.00038: Theorem 3.4.
