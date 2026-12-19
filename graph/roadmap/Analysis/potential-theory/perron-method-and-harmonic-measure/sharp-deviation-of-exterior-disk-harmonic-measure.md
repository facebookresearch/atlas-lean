# Sharp deviation of exterior-disk harmonic measure from uniform measure

Fix $r>a>0$ and $z=re^{i\theta}$. On the boundary circle $|w|=a$ let $m$ be uniform probability measure. Let $\omega_z$ represent evaluation at $z$ of the bounded exterior harmonic extension of continuous real boundary data. With $q=a/r$ one has

$$
\sup_{E\ {\rm Borel}}|\omega_z(E)-m(E)|=\frac{2}{\pi}\arcsin q.
$$

The open arc about $ae^{i\theta}$ of angular half-width $\arccos q$ attains the positive difference. In the dual norm on continuous real data the answer is twice as large:

$$
\sup_{\substack{g\ \mathrm{continuous}\\\|g\|_\infty\le1}}\left|\int g\,d\omega_z-\int g\,dm\right|=\frac{4}{\pi}\arcsin q.
$$

The second supremum is not attained at any finite $r>a$. Thus the worst error over the unit ball of continuous boundary data is asymptotic to $4a/(\pi r)$ as $r\to\infty$, independently of $\theta$.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [Harmonic functions composed with holomorphic maps are harmonic](../comp-analytic-at.md)
- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md)
- [The Poisson kernel has average one](../poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=239), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, Exercise 6.4.2(a), (6.4.16)–(6.4.18), printed pp. 229–230, for the setting: the bounded solution of the Dirichlet problem outside a disk. The main result is derived here.
