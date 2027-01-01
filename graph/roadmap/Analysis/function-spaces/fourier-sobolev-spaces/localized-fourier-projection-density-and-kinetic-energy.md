# Localized Fourier projection: density and kinetic energy

**Lemma (Frank, §1.3, pp. 4–5, calculation preceding (6)).** Let $L,\mu>0$, and let $\chi:\mathbb R^3\to\mathbb R$ be compactly supported and Lipschitz, with $|\chi|\le 1$ and $\chi(0)=1$. Write $M_L$ for multiplication by $\chi(x/L)$ and $P_\mu$ for the orthogonal projection in $L^2(\mathbb R^3)$ onto functions whose Fourier transforms vanish outside $\{\xi:|\xi|^2<\mu\}$, with Fourier phase $e^{-ix\cdot\xi}$. Then $M_LP_\mu M_L$ is a compact positive contraction with range in $H^1(\mathbb R^3)$.

Let $(\nu_n,u_n)$ be its nonzero eigenpairs, with eigenvalues repeated according to multiplicity and eigenfunctions orthonormal in $L^2(\mathbb R^3)$. If $\omega_3$ is the volume of the unit ball in $\mathbb R^3$, then for almost every $x\in\mathbb R^3$,

$$
\sum_n \nu_n |u_n(x)|^2 = \frac{\omega_3}{(2\pi)^3}\mu^{3/2}\chi(x/L)^2.
$$

Its weighted kinetic energy is

$$
\sum_n \nu_n\|\nabla u_n\|_2^2
= \frac{\omega_3}{(2\pi)^3}\left(\frac{3}{5}\mu^{5/2}L^3\|\chi\|_2^2 + \mu^{3/2}L\|\nabla\chi\|_2^2\right),
$$

where both norms on the right are taken over $\mathbb R^3$.

Frank uses these formulas to test the [Lieb–Thirring kinetic energy inequality](../lieb-thirring-kinetic.md) in its occupation-weighted form (Lemma 3).

## Sources

- Rupert L. Frank, *The Lieb–Thirring inequalities: Recent results and open problems*, arXiv:2007.09326v1 (2020), §1.3, pp. 4–5, Lemma 3 and the trial-operator calculation preceding equation (6). <https://arxiv.org/pdf/2007.09326v1>
