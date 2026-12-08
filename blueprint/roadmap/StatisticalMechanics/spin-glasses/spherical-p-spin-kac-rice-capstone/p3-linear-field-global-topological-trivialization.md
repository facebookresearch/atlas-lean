# Global topological trivialization of the 3-spin landscape by a linear rank-one field

Adding a linear rank-one external field $h \langle \sigma, v\rangle$ to the pure spherical $3$-spin Hamiltonian collapses the global complexity across the entire sphere to zero at the exact threshold $h_c(3) = \sqrt{3}$, leaving only two extrema for every $h > \sqrt{3}$.

Consider the pure spherical $3$-spin Hamiltonian on $S^{N-1}(\sqrt{N})$ perturbed by a deterministic rank-one linear magnetic field along $v \in S^{N-1}(\sqrt{N})$:

$$
H_{N, 3}^{h}(\sigma) := H_{N, 3}(\sigma) + h\, \langle \sigma, v \rangle, \qquad \sigma \in S^{N-1}(\sqrt{N}),\ h \ge 0,
$$

and let $\mathcal{N}_N(h) := \bigl|\{\sigma \in S^{N-1}(\sqrt{N}) : \nabla_{\mathbb{S}} H_{N, 3}^{h}(\sigma) = 0\}\bigr|$ be the total number of stationary points on the whole sphere.

**Theorem (Worked hypothesis-removal check, Part 3: global trivialization at $p = 3$).** Specializing Theorems 1.1 and 1.2 of Belius–Černý–Nakajima–Schmidt (2022) to the pure $3$-spin covariance $\xi(t) = t^3$ ($\xi'(1) = 3$, $\xi''(1) = 6$, $a = \xi'(1)/\xi''(1) = 1/2$):

1. (Exact global trivialization threshold $h_c(3) = \sqrt{3}$.) The critical field is

$$
h_c(3) = \sqrt{\xi''(1) - \xi'(1)} = \sqrt{6 - 3} = \sqrt{3} \approx 1.732051,
$$

with crossover point $h_c(3)\sqrt{a} = \sqrt{3/2} \approx 1.224745$.

2. (Monotone collapse of complexity across $0 \le h \le \sqrt{3}$.) The global annealed complexity $\Sigma_3^{\mathrm{tot}}(h) := \lim_{N \to \infty} N^{-1} \log \mathbb{E}[\mathcal{N}_N(h)]$ is given explicitly by

$$
\Sigma_3^{\mathrm{tot}}(h) = \begin{cases}
\dfrac{1}{2}\log 2 - \dfrac{h^2}{6}, & 0 \le h \le \sqrt{\dfrac{3}{2}}, \\[10pt]
\dfrac{1}{2}\biggl(\dfrac{h^2}{3} - 1 - \log\dfrac{h^2}{3}\biggr), & \sqrt{\dfrac{3}{2}} < h \le \sqrt{3}, \\[10pt]
0, & h > \sqrt{3}.
\end{cases}
$$

Notice that $\Sigma_3^{\mathrm{tot}}(0) = \frac{1}{2}\log 2$ recovers the pure $3$-spin total complexity, both pieces agree smoothly ($C^1$) at $h = \sqrt{3/2}$ with value $\frac{1}{2}\log 2 - \frac{1}{4}$, and $\Sigma_3^{\mathrm{tot}}(\sqrt{3}) = 0$.

3. (Complete disappearance of spurious minima for $h > \sqrt{3}$.) For every $h > \sqrt{3}$,

$$
\lim_{N \to \infty} \mathbb{E}\bigl[\mathcal{N}_N(h)\bigr] = 2,
\qquad
\lim_{N \to \infty} \mathbb{P}\bigl(\text{all critical points of } H_{N, 3}^{h} \text{ are one global maximum and one global minimum}\bigr) = 1.
$$

Thus every spurious local minimum and every saddle point across the entire sphere disappears simultaneously above $h_c(3) = \sqrt{3}$, because the linear field exerts a nonvanishing tangential force $h P_\sigma v$ even on the equator $\langle \sigma, v\rangle = 0$.

## Depends on

- [Topological trivialization of spherical spin glasses under an external field](../kac-rice-and-random-landscapes/topological-trivialization-with-external-field.md): general mixed $p$-spin external-field topological trivialization theorem
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): zero-field baseline $\Sigma_3 = \frac{1}{2}\log 2$
- [Equatorial vanishing obstruction for degree-p rank-one spikes (p >= 3)](spiked-p3-equatorial-band-obstruction.md): contrast with why degree-3 spikes vanish on the equator while degree-1 fields do not

## Proof depends on

- [Topological trivialization of spherical spin glasses under an external field](../kac-rice-and-random-landscapes/topological-trivialization-with-external-field.md): direct specialization of Theorems 1.1 and 1.2 of Belius–Černý–Nakajima–Schmidt (2022) to $\xi(t) = t^3$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), 12, Theorems 1.1 and 1.2 evaluated at $\xi(t) = t^3$, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
