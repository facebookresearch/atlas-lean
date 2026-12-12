# Haussler: pseudo-dimension and uniform convergence for real-valued losses

Haussler proved uniform convergence bounds for bounded real-valued function classes in terms of their pseudo-dimension, extending the VC theory of classification to regression and density estimation.

**Theorem (Haussler, 1992).** Let $F$ be a class of functions $f : X \to [0, M]$ with $M > 0$, satisfying measurability conditions under which the supremum below is a random variable. Its pseudo-dimension $\mathrm{Pdim}(F)$ is the VC dimension of $\{(x, r) \mapsto \mathbf{1}[f(x) > r] : f \in F\}$ on $X \times \mathbb{R}$. If $\mathrm{Pdim}(F) = d < \infty$, then there is an absolute constant $C$ such that for every probability measure $P$ on $X$, all $0 < \varepsilon \le M$ and $0 < \delta < 1$, and every integer

$$
m \ge C\,\frac{M^2}{\varepsilon^2}\left(d\log\frac{2M}{\varepsilon} + \log\frac{2}{\delta}\right) \quad\text{with } m \ge 1,
$$

with probability at least $1 - \delta$ over $x_1, \ldots, x_m$ drawn i.i.d. from $P$, $\sup_{f \in F}\bigl|\frac1m\sum_{i=1}^m f(x_i) - \mathbb{E}_P f\bigr| \le \varepsilon$. (The factors $\log(2M/\varepsilon) \ge \log 2$ and $\log(2/\delta) \ge \log 2$ keep the requirement nonvacuous as $\varepsilon \to M$ and $\delta \to 1$; without them a class of indicators of $d$-element subsets of a large finite set would violate the bound.)

## Expansion

Symmetrize with a ghost sample and random signs, reducing the problem to a supremum over the restriction of $F$ to $2m$ points. Bound the $L_1$ (empirical) covering number of $F$ on those points at scale $\varepsilon/8$ by $(cM/\varepsilon)^{O(d)}$ using Haussler's packing bound for classes of finite pseudo-dimension, obtained from the VC dimension of the subgraph class by discretizing the range $[0, M]$. Hoeffding's inequality applied to each element of the cover and a union bound give a tail bound $4\,\mathcal{N}\,e^{-m\varepsilon^2/(cM^2)}$, which is at most $\delta$ under the stated sample size.

Key unstated prerequisites needed before this node is ready for formalization:

- Pseudo-dimension and subgraph classes.
- Haussler's packing (covering-number) bound for classes of finite pseudo-dimension.
- Symmetrization and Hoeffding's inequality with a union bound over a cover.

## Depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- D. Haussler, "Decision theoretic generalizations of the PAC model for neural net and other learning applications", Information and Computation 100(1) (1992), 78–150, [doi:10.1016/0890-5401(92)90010-D](https://doi.org/10.1016/0890-5401%2892%2990010-D) (uniform convergence bounds via pseudo-dimension and covering numbers).
