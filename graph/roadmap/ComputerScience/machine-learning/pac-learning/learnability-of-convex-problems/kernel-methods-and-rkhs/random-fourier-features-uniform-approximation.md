# Uniform approximation of shift-invariant kernels by random Fourier features

For a shift-invariant kernel on a compact set in $\mathbb{R}^d$, $D$ paired random Fourier features approximate the kernel uniformly within $\varepsilon$ except with probability exponentially small in $D\varepsilon^2/d$.

Let $k(x, y) = \kappa(x - y)$ be a continuous positive definite shift-invariant kernel on $\mathbb{R}^d$ with $\kappa(0) = 1$. Assume that its spectral law has a density $p$, symmetric about the origin, so that $\kappa(\Delta) = \int\cos\langle\omega, \Delta\rangle\,p(\omega)\,d\omega$, and that $\sigma_p^2 = \mathbb{E}_p\|\omega\|^2 < \infty$. Neither is automatic: for $k = 1$ the spectral law is a point mass. Draw $\omega_1, \dots, \omega_D \sim p$ i.i.d. and use the paired feature map

$$
z(x) = \frac{1}{\sqrt D}\big( \cos\langle\omega_1, x\rangle, \sin\langle\omega_1, x\rangle, \dots, \cos\langle\omega_D, x\rangle, \sin\langle\omega_D, x\rangle \big) \in \mathbb{R}^{2D},
$$

so that $z(x)^{\top}z(y) = \frac1D\sum_j\cos\langle\omega_j, x - y\rangle$, an average of i.i.d. terms in $[-1,1]$ with mean $\kappa(x - y)$. Let $\mathcal{M} \subseteq \mathbb{R}^d$ be compact.

**Theorem (Rahimi-Recht).** For every $\varepsilon > 0$,

$$
\Pr\Big( \sup_{x, y \in \mathcal{M}}\big| z(x)^{\top}z(y) - k(x, y) \big| \ge \varepsilon \Big) \le 2^{8}\Big( \frac{\sigma_p\operatorname{diam}(\mathcal{M})}{\varepsilon} \Big)^{2}\exp\Big( -\frac{D\varepsilon^{2}}{4(d + 2)} \Big).
$$

Consequently, for $\eta \in (0,1)$ the failure probability is at most $\eta$ for every integer $D \ge 1$ with $D \ge \frac{4(d+2)}{\varepsilon^2}\log\max\Big(1, \frac{2^{8}\sigma_p^2\operatorname{diam}(\mathcal{M})^2}{\varepsilon^2\eta}\Big)$ (the argument of the maximum may be $0$, in which case the condition is just $D \ge 1$); if $\mathcal{M}$ is a single point the paired map is exact and the probability is $0$. The random-phase map $\sqrt{2/D}(\cos(\langle\omega_j, x\rangle + b_j))_j$ is not covered by this statement.

## Expansion

For the paired map the error $f(\Delta) = z(x)^{\top}z(y) - \kappa(\Delta)$ is a function of $\Delta = x - y$ alone, with mean zero and bounded summands, so Hoeffding's inequality gives pointwise concentration. Cover the difference set $\mathcal{M}_\Delta = \{x - y\}$, of diameter at most $2\operatorname{diam}(\mathcal{M})$, by an $r$-net with $O((\operatorname{diam}/r)^d)$ anchors, apply the pointwise bound at the anchors, and control the Lipschitz constant of $f$, that is $\sup_\Delta\|\nabla f(\Delta)\|$, by the average frequency norm: it is at most $\frac1D\sum_j\|\omega_j\| + \mathbb{E}_p\|\omega\|$, whose second moment is at most $4\sigma_p^2$, so Markov's inequality applies. A bound on $\mathbb{E}\|\nabla f(\Delta)\|^2$ for each single $\Delta$ would not bound the supremum. Optimizing $r$ yields a bound of the stated form. A good expansion adds pages for the net argument on the difference set and the Lipschitz control.

## Depends on

None.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- Ali Rahimi, Benjamin Recht, *Random features for large-scale kernel machines*, Advances in Neural Information Processing Systems 20 (NIPS 2007) (2007), Claim 1 and its proof (uniform convergence of Fourier features with the paired cosine-sine map). [https://proceedings.neurips.cc/paper_files/paper/2007/hash/013a006f03dbc5392effeb8f18fda755-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2007/hash/013a006f03dbc5392effeb8f18fda755-Abstract.html)
