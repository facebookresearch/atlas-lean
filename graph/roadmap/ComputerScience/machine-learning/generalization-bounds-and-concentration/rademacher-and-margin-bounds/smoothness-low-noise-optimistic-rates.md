# Smoothness, low noise and fast rates (optimistic rates)

Srebro, Sridharan and Tewari proved optimistic generalization bounds for smooth nonnegative losses: the excess risk interpolates between the slow rate of order 1/sqrt(n) and the fast rate of order 1/n according to the best achievable risk.

**Theorem (Srebro–Sridharan–Tewari, 2010).** Let $\phi : \mathbb{R} \times \mathcal{Y} \to [0, b]$ be a loss such that, for each $y$, $t \mapsto \phi(t, y)$ is nonnegative and differentiable with $H$-Lipschitz derivative. Let $\mathcal{F}$ be a class of real-valued predictors, $L(f) = \mathbb{E}\phi(f(X), Y)$ and $\hat L(f) = \frac1n\sum_{i=1}^n \phi(f(X_i), Y_i)$ for an i.i.d. sample of size $n \ge 2$, and let $\mathfrak{R}_n(\mathcal{F})$ be the worst-case Rademacher complexity of $\mathcal{F}$ over samples of size $n$. There is an absolute constant $K$ such that for every $0 < \delta < 1$, with probability at least $1 - \delta$, simultaneously for all $f \in \mathcal{F}$,

$$
L(f) \le \hat L(f) + K\left(\sqrt{\hat L(f)}\left(\sqrt{H}\,\log^{1.5} n\,\mathfrak{R}_n(\mathcal{F}) + \sqrt{\frac{b\log(1/\delta)}{n}}\right) + H\log^3 n\,\mathfrak{R}_n^2(\mathcal{F}) + \frac{b\log(1/\delta)}{n}\right).
$$

Consequently, let $\tau \ge 0$ and let $\hat f \in \mathcal{F}$ be any $\tau$-approximate empirical minimizer, $\hat L(\hat f) \le \inf_{f \in \mathcal{F}} \hat L(f) + \tau$. For every fixed $f_0 \in \mathcal{F}$, with probability at least $1 - 2\delta$,

$$
L(\hat f) \le L(f_0) + K'\left(\sqrt{L(f_0)}\,r_n + r_n^2 + \tau\right), \qquad r_n = \sqrt{H}\log^{1.5} n\,\mathfrak{R}_n(\mathcal{F}) + \sqrt{\frac{b\log(1/\delta)}{n}},
$$

for an absolute constant $K'$; in particular, if $L^* = \min_{f \in \mathcal{F}} L(f)$ is attained, then $L(\hat f) \le L^* + K'(\sqrt{L^*}\,r_n + r_n^2 + \tau)$. The optimization tolerance $\tau$ cannot be dropped: an approximate minimizer may have empirical, and population, excess risk $\tau$.

## Expansion

The key lemma is a self-bounding property of smooth nonnegative functions: $|\phi'(t, y)|^2 \le 4H\phi(t, y)$. It implies that the class of losses restricted to predictors with empirical loss at most $r$ has local Rademacher complexity of order $\sqrt{H r}\log^{1.5} n\,\mathfrak{R}_n(\mathcal{F})$, via a covering-number argument (Dudley's entropy integral and a fat-shattering bound for the Lipschitz composition). Plugging this local complexity into the localization framework of Bartlett, Bousquet and Mendelson, and solving the fixed-point inequality, yields the uniform bound; the excess-risk corollary combines it with Bernstein's inequality for the fixed comparator $f_0$, using $\hat L(\hat f) \le \hat L(f_0) + \tau$ and absorbing the mixed term $\sqrt{\tau}\,r_n \le (\tau + r_n^2)/2$.

Key unstated prerequisites needed before this node is ready for formalization:

- The self-bounding inequality $|\phi'|^2 \le 4H\phi$ for nonnegative $H$-smooth functions.
- Local Rademacher complexities and the fixed-point form of localized generalization bounds.
- Dudley's entropy integral and covering numbers of Lipschitz compositions.

## Depends on

- [Rademacher generalization bound for bounded function classes](rademacher-generalization-bound.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](rademacher-generalization-bound.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-fast-rates/localized-rademacher-and-gaussian-complexity.md)

## Sources

- N. Srebro, K. Sridharan and A. Tewari, "Smoothness, low noise and fast rates", Advances in Neural Information Processing Systems 23 (2010), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2010/hash/76cf99d3614e23eabab16fb27e944bf9-Abstract.html) (main uniform bound for smooth losses and its excess-risk corollary).
