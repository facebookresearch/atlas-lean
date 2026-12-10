# Localized Rademacher and Gaussian complexities

Localized Rademacher and Gaussian complexities measure the expected supremum of a Rademacher or Gaussian process restricted to the subset of a function class whose population or empirical second moment is at most $r$.

Let $n \ge 1$, let $X_1, \dots, X_n$ be i.i.d. draws from a probability measure $P$ on $\mathcal{X}$, let $\varepsilon_1, \dots, \varepsilon_n$ be i.i.d. Rademacher signs ($\mathbb{P}(\varepsilon_i = \pm 1) = 1/2$) independent of the sample, and let $g_1, \dots, g_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ be independent standard Gaussians independent of the sample. For a countable class $\mathcal{F}$ of square-integrable measurable functions on $(\mathcal{X}, P)$ and a radius $r \ge 0$, the **population localized Rademacher complexity** and **localized Gaussian complexity** at variance radius $r$ are

$$
\mathcal{R}_n(\mathcal{F}; r) = \mathbb{E}_{X, \varepsilon}\left[\sup_{f \in \mathcal{F},\; \mathbb{E}_P[f^2] \le r} \frac{1}{n} \sum_{i=1}^n \varepsilon_i f(X_i)\right], \qquad \mathcal{G}_n(\mathcal{F}; r) = \mathbb{E}_{X, g}\left[\sup_{f \in \mathcal{F},\; \mathbb{E}_P[f^2] \le r} \frac{1}{n} \sum_{i=1}^n g_i f(X_i)\right],
$$

taking the supremum over an empty slice to be $0$. Replacing $\mathbb{E}_P[f^2] \le r$ with the empirical constraint $\frac{1}{n} \sum_{i=1}^n f(X_i)^2 \le r$ and taking expectation over $\varepsilon$ (or $g$) conditional on $X_1, \dots, X_n$ defines the **empirical localized Rademacher complexity** $\hat{\mathcal{R}}_n(\mathcal{F}; r)$ and **empirical localized Gaussian complexity** $\hat{\mathcal{G}}_n(\mathcal{F}; r)$.

## Depends on

- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md)
- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)

## Proof depends on

- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md)
- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Section 2 and Section 3. <https://doi.org/10.1214/009053605000000282>
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press (2019), Chapter 13 and Chapter 14. <https://doi.org/10.1017/9781108627771>
