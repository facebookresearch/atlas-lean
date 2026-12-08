# Auffinger–Ben Arous–Černý exact finite-N complexity identities

Combining the spherical Kac–Rice formula with the shifted-GOE conditional Hessian and Selberg's Vandermonde reduction expresses $\mathbb{E}[\mathrm{Crt}_{N,k}(B)]$ and $\mathbb{E}[\mathrm{Crt}_N(B)]$ exactly at every finite dimension $N \ge 2$ via a single $\mathrm{GOE}^N$ eigenvalue.

Let $N \ge 2$ and $p \ge 2$ be integers, let $\operatorname{Crt}_{N, k}(B)$ and $\operatorname{Crt}_N(B)$ be the critical-point counters of the pure spherical $p$-spin Hamiltonian $H_{N, p}$ on $S^{N-1}(\sqrt{N})$, and let $\lambda_0^N \le \lambda_1^N \le \dots \le \lambda_{N-1}^N$ and $\rho_N$ be the ordered eigenvalues and mean empirical spectral density of $M_N \sim \mathrm{GOE}^N$ normalized with support $[-\sqrt{2}, \sqrt{2}]$.

**Theorem (Auffinger–Ben Arous–Černý, 2013, Theorems 2.1 and 2.2).** For every integer $N \ge 2$, every integer $p \ge 2$, every Borel set $B \subset \mathbb{R}$, and every $k \in \{0, 1, \dots, N - 1\}$:

1. (Exact index-$k$ expectation.)

$$
\mathbb{E}\bigl[\operatorname{Crt}_{N, k}(B)\bigr]
= 2 \sqrt{\frac{2}{p}}\, (p - 1)^{N/2}\, \mathbb{E}_{\mathrm{GOE}^N}\biggl[\exp\biggl(-N\, \frac{p - 2}{2 p}\, (\lambda_k^N)^2\biggr)\, \mathbf{1}\biggl\{\lambda_k^N \in \sqrt{\frac{p}{2(p - 1)}}\, B\biggr\}\biggr].
$$

2. (Exact total expectation.) Summing over $k = 0, 1, \dots, N - 1$ yields

$$
\mathbb{E}\bigl[\operatorname{Crt}_{N}(B)\bigr]
= 2 N \sqrt{\frac{2}{p}}\, (p - 1)^{N/2} \int_{\sqrt{\frac{p}{2(p - 1)}}\, B} \exp\biggl(-\frac{N(p - 2)}{2 p}\, x^2\biggr)\, \rho_N(x)\, dx.
$$

Notice that the sphere area $\operatorname{Area}(S^{N-1}(\sqrt{N})) = 2 \pi^{N/2} N^{(N-1)/2} / \Gamma(N/2)$, the gradient density $(2\pi p)^{-(N-1)/2}$, the energy density $\sqrt{N/(2\pi)}$, the Hessian scaling $(2p(p-1))^{(N-1)/2}$, and the GOE determinant prefactor $\sqrt{2}\,\Gamma(N/2) N^{-N/2}$ cancel identically at every finite $N \ge 2$ (leaving no Stirling approximation error), producing $2\sqrt{2/p}\,(p-1)^{N/2}$.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](pure-spherical-p-spin-hamiltonian.md): critical-point counters $\mathrm{Crt}_{N,k}(B)$ and $\mathrm{Crt}_N(B)$
- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): spherical Kac–Rice formula
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): shifted-GOE conditional Hessian law and gradient density at $0$
- [GOE determinant representation and semicircle logarithmic potential](goe-determinant-representation-and-semicircle-potential.md): exact GOE determinant reduction to $f_{\lambda_k^N}$ and $\rho_N$

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): exact Kac–Rice integral over $S^{N-1}(\sqrt{N})$
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](conditional-hessian-law-of-pure-spherical-p-spin.md): substitution of $p_{\nabla H}(0) = (2\pi p)^{-(N-1)/2}$, $H/N \sim \mathcal{N}(0, 1/N)$, and Hessian rescaling
- [GOE determinant representation and semicircle logarithmic potential](goe-determinant-representation-and-semicircle-potential.md): change of variables $x = u \sqrt{p / (2(p - 1))}$ and algebraic cancellation of $\Gamma(N/2)$, $\pi^{N/2}$, and $N^{N/2}$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorems 2.1 and 2.2, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
