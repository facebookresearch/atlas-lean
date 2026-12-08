# Localized Rademacher complexity of a star-shaped class is sub-root

When a function class $\mathcal{F}$ is star-shaped around zero, both its population localized Rademacher complexity $r \mapsto \mathcal{R}_n(\mathcal{F}; r)$ and its empirical counterpart $r \mapsto \hat{\mathcal{R}}_n(\mathcal{F}; r)$ are sub-root functions of the squared radius $r$.

Let $n \ge 1$, let $(\mathcal{X}, P)$ be a probability space, and let $\mathcal{F}$ be a countable class of square-integrable measurable functions that is star-shaped around $0$ (so $\alpha f \in \mathcal{F}$ for all $f \in \mathcal{F}$ and $\alpha \in [0, 1]$). Then (Bartlett–Bousquet–Mendelson Lemma 3.4) the population localized Rademacher complexity $\psi(r) = \mathcal{R}_n(\mathcal{F}; r)$ and, for any fixed sample, the empirical localized Rademacher complexity $\hat{\psi}(r) = \hat{\mathcal{R}}_n(\mathcal{F}; r)$ are sub-root functions on $[0, \infty)$: each is nonnegative, nondecreasing, and for all $0 < r_1 \le r_2$,

$$
\frac{\psi(r_2)}{\sqrt{r_2}} \le \frac{\psi(r_1)}{\sqrt{r_1}}.
$$

To prove the ratio inequality, let $f \in \mathcal{F}$ satisfy $\mathbb{E}_P[f^2] \le r_2$, and set $\alpha = \sqrt{r_1 / r_2} \in (0, 1]$. By star-shapedness, $\alpha f \in \mathcal{F}$ and $\mathbb{E}_P[(\alpha f)^2] = \alpha^2 \mathbb{E}_P[f^2] \le r_1$. Taking suprema and expectations yields $\alpha \, \psi(r_2) \le \psi(r_1)$, which rearranges to $\psi(r_2)/\sqrt{r_2} \le \psi(r_1)/\sqrt{r_1}$.

## Depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Proof depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Lemma 3.4. <https://doi.org/10.1214/009053605000000282>
