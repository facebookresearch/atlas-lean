# Topological trivialization of spherical spin glasses under an external field

Adding a linear external magnetic field $h \langle \sigma, \mathbf{u}_N \rangle$ to a mixed spherical $p$-spin Hamiltonian triggers a sharp topological trivialization transition at $h_c = \sqrt{\xi''(1) - \xi'(1)}$: for $h > h_c$, only two critical points survive.

Let $N \ge 2$, let $H_N(\sigma)$ be an isotropic centered Gaussian mixed spherical spin-glass Hamiltonian on $S^{N-1}(\sqrt{N})$ with mixture polynomial $\xi(t) = \sum_{p \ge 2} \gamma_p^2 t^p$ satisfying $\xi''(1) \ge \xi'(1) > 0$, and let $\mathbf{u}_N \in S^{N-1}(\sqrt{N})$ be a fixed unit-overlap direction ($\|\mathbf{u}_N\|_2 = \sqrt{N}$). For external field strength $h \ge 0$, define

$$
H_N^{h}(\sigma) := H_N(\sigma) + h\, \langle \sigma, \mathbf{u}_N \rangle, \qquad \sigma \in S^{N-1}(\sqrt{N}),
$$

and let $\mathcal{N}_N := \bigl|\{\sigma \in S^{N-1}(\sqrt{N}) : \nabla_{\mathbb{S}} H_N^{h}(\sigma) = 0\}\bigr|$ be the total number of stationary points. Define the *critical trivialization field*

$$
h_c := \sqrt{\xi''(1) - \xi'(1)} \ge 0
\qquad \Bigl(\text{for pure } p\text{-spin } \xi(t) = t^p:\ h_c(p) = \sqrt{p(p - 2)}\Bigr).
$$

**Theorem (Belius–Černý–Nakajima–Schmidt, 2022, Theorems 1.1 and 1.2).**

1. (Global topological trivialization above $h_c$.) Whenever $h > h_c$, the landscape becomes topologically trivial (diffeomorphic to a height function on $S^{N-1}$ with only two extrema):

$$
\lim_{N \to \infty} \mathbb{E}\bigl[\mathcal{N}_N\bigr] = 2,
\qquad
\lim_{N \to \infty} \mathbb{P}\bigl(\mathcal{N}_N = 2,\ \text{one global maximum and one global minimum}\bigr) = 1.
$$

Moreover, the global maximum $\sigma^*$ satisfies $N^{-1} H_N^h(\sigma^*) \to \sqrt{\xi'(1) + h^2}$ and $R(\sigma^*, \mathbf{u}_N) \to h / \sqrt{\xi'(1) + h^2}$ in probability.

2. (Exact subcritical complexity for $0 \le h \le h_c$.) Setting $a := \xi'(1) / \xi''(1) \in (0, 1]$ (with $\xi''(1) > \xi'(1)$), the total annealed complexity decreases continuously to $0$ at $h = h_c$:

$$
\lim_{N \to \infty} \frac{1}{N} \log \mathbb{E}\bigl[\mathcal{N}_N\bigr] = \begin{cases}
\dfrac{1}{2}\log\dfrac{\xi''(1)}{\xi'(1)} - \dfrac{h^2}{2 \xi'(1)}, & 0 \le h \le h_c \sqrt{a}, \\[10pt]
\dfrac{1}{2}\biggl(\dfrac{h^2}{h_c^2} - 1 - \log \dfrac{h^2}{h_c^2}\biggr), & h_c \sqrt{a} < h \le h_c.
\end{cases}
$$

## Depends on

- [Isotropic Gaussian random fields on the high-dimensional sphere](isotropic-gaussian-fields-on-the-sphere.md): mixed spherical spin-glass Hamiltonian $H_N$ with covariance $N \xi(R)$
- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): Kac–Rice formula on $S^{N-1}(\sqrt{N})$
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](auffinger-ben-arous-cerny-annealed-complexity.md): zero-field complexity $\frac{1}{2}\log(\xi''(1)/\xi'(1))$ recovered at $h = 0$

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): exact Kac–Rice integral parameterized by latitude $\gamma = R(\sigma, \mathbf{u}_N)$ and radial derivative $x$
- [GOE determinant representation and semicircle logarithmic potential](goe-determinant-representation-and-semicircle-potential.md): GOE one-point density reduction and semicircle logarithmic potential

## Expansion

Break into: (1) exact finite-$N$ Kac–Rice representation of $\mathbb{E}[\mathcal{N}_N]$ as a two-dimensional integral over latitude $\gamma \in (-1, 1)$ and radial derivative $x \in \mathbb{R}$ (Proposition 2.1 of BCNS 2022); (2) variational maximization of the resulting exponent $F(x, \gamma)$ showing that for $h > h_c$ the unique maximizers $\pm(x_*, \gamma_*)$ lie outside the semicircle bulk and yield exponential rate $0$; (3) Laplace saddle-point evaluation of the $O(1)$ prefactor around $\pm(x_*, \gamma_*)$ proving $\mathbb{E}[\mathcal{N}_N] \to 2$; (4) deduction of $\mathbb{P}(\mathcal{N}_N = 2) \to 1$ from the topological lower bound $\mathcal{N}_N \ge 2$ on the compact sphere $S^{N-1}$ via Markov's inequality on $\mathcal{N}_N - 2$.

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), 12, Theorems 1.1 and 1.2, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
- Y. V. Fyodorov and P. Le Doussal, "Topology Trivialization and Large Deviations for the Minimum in the Simplest Random Optimization", *Journal of Statistical Physics* 154 (2014), 466–490 ($p = 2$ spherical case), [doi:10.1007/s10955-013-0838-1](https://doi.org/10.1007/s10955-013-0838-1).
