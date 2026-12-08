# Topological dichotomy between p = 2 and p = 3 spherical spin-glass landscapes

Comparing the pure spherical $p$-spin landscapes at $p = 2$ and $p = 3$ exhibits a sharp transition from topological triviality ($2N$ critical points, complexity $0$, no spurious minima) to glassy exponential roughness (total complexity $\frac{1}{2}\log 2$ and spurious minima complexity $\frac{1}{2}\log 2 - \frac{1}{3}$).

Consider the pure spherical $p$-spin Hamiltonians $H_{N, p}(\sigma)$ on $S^{N-1}(\sqrt{N})$ at $p = 2$ and $p = 3$.

**Theorem (Worked $p = 2$ vs $p = 3$ complexity dichotomy).** As $N \to \infty$:

1. (Quadratic case $p = 2$: topologically trivial.)
   - Exact count: $\operatorname{Crt}_N(\mathbb{R}) = 2N$ and $\operatorname{Crt}_{N, 0}(\mathbb{R}) = 2$ almost surely for every $N \ge 2$.
   - Total exponential complexity: $\Sigma_2 = \lim_{N \to \infty} N^{-1} \log \mathbb{E}[\operatorname{Crt}_N(\mathbb{R})] = \frac{1}{2}\log(2 - 1) = 0$.
   - Local-minima complexity: $\Sigma_{2, \min} = 0$, and the threshold energy equals the ground-state energy: $E_0(2) = E_\infty(2) = \sqrt{2}$ (zero energy gap for spurious local minima; every local minimum is a global minimum $\pm \sqrt{N}\, v_1$).

2. (Cubic case $p = 3$: exponentially rough glassy landscape.)
   - Total exponential complexity: $\Sigma_3 = \lim_{N \to \infty} N^{-1} \log \mathbb{E}[\operatorname{Crt}_N(\mathbb{R})] = \frac{1}{2}\log(3 - 1) = \frac{1}{2}\log 2 \approx 0.346574 > 0$.
   - Local-minima complexity: $\Sigma_{3, \min} = \frac{1}{2}\log 2 - \frac{1}{3} \approx 0.013240 > 0$, strictly positive on the non-degenerate energy band $(-E_0(3), -E_\infty(3)] \approx (-1.65700, -1.63299]$.
   - Quenched minima and layered annealed saddles: with probability tending to $1$, $H_{N, 3}$ has exponentially many spurious local minima throughout $(-E_0(3), -E_\infty(3))$ strictly above its ground state $-E_0(3)$; in expectation (annealed complexity), index-$k$ saddles ($k \ge 1$) have strictly positive exponential complexity $\Theta_{k, 3}(u) > 0$ on $(-E_k(3), -E_\infty(3)]$ (with $-E_0(3) < -E_1(3) \approx -1.65287 < \dots < -E_\infty(3)$), and total critical points have strictly positive annealed complexity $\Theta_3(u) > 0$ on $(-E_0(3), \infty)$.

3. (Algebraic origin of the jump.) In the Kac–Rice prefactor $(p - 1)^{N/2} = \bigl(\xi''(1)/\xi'(1)\bigr)^{N/2}$, the Hessian variance scale $\xi''(1) = p(p - 1)$ strictly exceeds the gradient variance scale $\xi'(1) = p$ if and only if $p \ge 3$; at $p = 2$, $\xi''(1) = \xi'(1) = 2$ makes the Jacobian-to-gradient-density ratio exactly $1$ on the exponential scale.

## Depends on

- [Eigenvector classification of critical points in the spherical 2-spin model](p2-spherical-model-eigenvector-critical-points.md): exact $2N$ eigenvector classification for $p = 2$
- [Zero annealed complexity and topological triviality for p = 2](p2-spherical-model-zero-complexity-triviality.md): zero complexity $\Sigma_2 = 0$ and $E_0(2) = E_\infty(2) = \sqrt{2}$
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): strictly positive total complexity $\Sigma_3 = \frac{1}{2}\log 2$ for $p = 3$
- [Worked spurious local-minima complexity band for the spherical 3-spin model](p3-spherical-spurious-local-minima-band.md): strictly positive spurious-minima band $(-E_0(3), -E_\infty(3)]$ for $p = 3$

## Proof depends on

- [Zero annealed complexity and topological triviality for p = 2](p2-spherical-model-zero-complexity-triviality.md): zero complexity and $E_0(2) = E_\infty(2)$ at $p = 2$
- [Worked total complexity Sigma_3 = (1/2) log 2 for the spherical 3-spin model](p3-spherical-total-complexity-log2-over-2.md): total complexity $\Sigma_3 = \frac{1}{2}\log 2$ at $p = 3$
- [Worked spurious local-minima complexity band for the spherical 3-spin model](p3-spherical-spurious-local-minima-band.md): quenched spurious-minima band at $p = 3$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, §§2.1–2.2, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
