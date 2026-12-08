# Subag's second-moment quenched complexity matching

For pure spherical $p$-spin glasses with $p \ge 3$, Subag proved that the second moment of low-energy critical-point counts $\mathrm{Crt}_N(u)$ matches the squared first moment, proving quenched concentration around $\Theta_p(u)$ and $\Theta_{0,p}(u)$ below $-E_\infty(p)$.

Let $p \ge 3$ be an integer, and let $-E_0(p) < -E_\infty(p) = -2\sqrt{(p-1)/p}$ be the ground-state and threshold energy densities of the pure spherical $p$-spin Hamiltonian $H_{N, p}$ on $S^{N-1}(\sqrt{N})$. For $u \in (-E_0(p), -E_\infty(p))$, let $\operatorname{Crt}_N(u) := \operatorname{Crt}_N((-\infty, u))$ count all critical points and $\operatorname{Crt}_{N, 0}(u) := \operatorname{Crt}_{N, 0}((-\infty, u))$ count local minima below intensive energy $u$.

**Theorem (Subag, 2017, Theorem 1 and Corollary 2; local-minima corollary via ABC, 2013, Theorem 2.17(a) and Corollary 2.18).** For every integer $p \ge 3$ and every $u \in (-E_0(p), -E_\infty(p))$:

1. (Sharp second-moment matching for $\operatorname{Crt}_N(u)$.) The ratio of the second moment to the squared first moment of $\operatorname{Crt}_N(u)$ converges to $1$ as $N \to \infty$:

$$
\lim_{N \to \infty} \frac{\mathbb{E}\bigl[\operatorname{Crt}_{N}(u)^2\bigr]}{\bigl(\mathbb{E}\bigl[\operatorname{Crt}_{N}(u)\bigr]\bigr)^2} = 1.
$$

2. (Quenched complexity concentration for total critical points and local minima.) By Chebyshev's inequality, $\operatorname{Crt}_N(u) / \mathbb{E}[\operatorname{Crt}_N(u)] \to 1$ in probability as $N \to \infty$. Moreover, by Auffinger–Ben Arous–Černý (2013, Theorem 2.17(a) and Corollary 2.18), for every $u < -E_\infty(p)$ the expected count of non-minimum critical points is exponentially smaller than $\mathbb{E}[\operatorname{Crt}_N(u)]$ ($\mathbb{E}[\operatorname{Crt}_N(u) - \operatorname{Crt}_{N, 0}(u)] / \mathbb{E}[\operatorname{Crt}_N(u)] \to 0$), so Markov's inequality on $\operatorname{Crt}_N(u) - \operatorname{Crt}_{N, 0}(u) \ge 0$ yields $\operatorname{Crt}_{N, 0}(u) / \mathbb{E}[\operatorname{Crt}_{N, 0}(u)] \to 1$ in probability as well, and therefore

$$
\frac{1}{N} \log \operatorname{Crt}_{N}(u) \;\xrightarrow{\;\mathbb{P}\;}\; \Theta_{p}(u) > 0,
\qquad
\frac{1}{N} \log \operatorname{Crt}_{N, 0}(u) \;\xrightarrow{\;\mathbb{P}\;}\; \Theta_{0, p}(u) = \Theta_{p}(u) > 0.
$$

3. (Ground-state energy matching.) Taking $u \downarrow -E_0(p)$ proves that the minimum energy density converges in probability to $-E_0(p)$ for every $p \ge 3$ (both odd and even): $\min_{\sigma \in S^{N-1}(\sqrt{N})} N^{-1} H_{N,p}(\sigma) \to -E_0(p)$ in probability.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): critical-point counters $\mathrm{Crt}_{N,0}(u)$ and $\mathrm{Crt}_N(u)$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](auffinger-ben-arous-cerny-annealed-complexity.md): annealed complexity $\Theta_{0,p}(u), \Theta_p(u)$ and thresholds $-E_0(p) < -E_\infty(p)$

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): two-point Kac–Rice formula on $S^{N-1}(\sqrt{N}) \times S^{N-1}(\sqrt{N})$ parameterized by overlap $r = R(\sigma, \sigma')$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](auffinger-ben-arous-cerny-annealed-complexity.md): first-moment asymptotics and Theorem 2.17(a) / Corollary 2.18 dominance of local minima below $-E_\infty(p)$
- [GOE determinant representation and semicircle logarithmic potential](goe-determinant-representation-and-semicircle-potential.md): GOE determinant asymptotics for correlated conditional Hessians at overlap $r$

## Expansion

Break into: (1) two-point Kac–Rice integral over pairs $(\sigma, \sigma')$ at overlap $r \in (-1, 1)$ separating near-orthogonal pairs $|r| \le \varepsilon$ from correlated pairs $|r| > \varepsilon$; (2) conditional joint distribution of the two Riemannian Hessians $(\nabla_{\mathbb{S}}^2 H(\sigma), \nabla_{\mathbb{S}}^2 H(\sigma'))$ given both gradients vanish (a correlated GOE pair with finite-rank perturbations depending on $r$); (3) upper bound on the correlated pair complexity $\Psi_p(r, u) < 2 \Theta_{p}(u)$ for all $r \neq 0$ when $u \in (-E_0(p), -E_\infty(p))$; (4) sharp asymptotic evaluation of the $|r| = O(N^{-1/2})$ region showing ratio convergence to $1$, followed by Markov's inequality on $\mathrm{Crt}_N(u) - \mathrm{Crt}_{N,0}(u)$ via ABC Theorem 2.17(a) and Corollary 2.18.

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, Theorem 1 and Corollary 2, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139).
- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorem 2.17(a) and Corollary 2.18, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
