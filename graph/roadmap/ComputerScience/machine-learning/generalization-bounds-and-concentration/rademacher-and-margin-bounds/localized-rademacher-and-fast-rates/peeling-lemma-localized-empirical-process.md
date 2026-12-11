# Peeling bound for variance-weighted Rademacher averages

Partitioning a bounded function class into geometric shells of a variance proxy $T(f)$ bounds the expected Rademacher average of the weighted class $\mathcal{G}_r = \{r f / w(f) : f \in \mathcal{F}\}$ by $\frac{\psi(r)}{B}\bigl(1 + \sqrt{\lambda}\sum_{j=0}^k \lambda^{-j/2}\bigr)$, which is at most $5 \psi(r) / B$ when $\lambda = 4$.

Let $\mathcal{F}$ be a countable class of measurable functions with ranges in $[a, b]$ ($a < b$, $b > 0$), let $T : \mathcal{F} \to [0, \infty)$ satisfy $T(f) \le B \, P f$ for all $f \in \mathcal{F}$ ($B > 0$), let $r > 0$ and $\lambda > 1$, and let $\psi : [0, \infty) \to [0, \infty)$ be a sub-root function obeying $\psi(s) \ge B \, \mathbb{E} R_n\bigl(\{f \in \mathcal{F} : T(f) \le s\}\bigr)$ for all $s \ge r$. Define the shell weight $w(f) = \min\{r \lambda^k : k \in \mathbb{N},\; r \lambda^k \ge T(f)\}$ and the weighted class $\mathcal{G}_r = \{r f / w(f) : f \in \mathcal{F}\} \subseteq \operatorname{star}(\mathcal{F}, 0)$.

Then (Bartlett–Bousquet–Mendelson, proof of Theorem 3.3, display (3.1)), letting $k \in \mathbb{N}$ be the smallest integer with $r \lambda^{k + 1} \ge B b$,

$$
\mathbb{E} R_n(\mathcal{G}_r) \le \frac{\psi(r)}{B} \left(1 + \sqrt{\lambda} \sum_{j=0}^{k} \lambda^{-j/2}\right),
$$

and in particular for $\lambda = 4$ the right-hand side is at most $5 \psi(r) / B$.

## Depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Proof depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Unique positive fixed point of a sub-root function](sub-root-unique-positive-fixed-point.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, proof of Theorem 3.3, display (3.1). <https://doi.org/10.1214/009053605000000282>
