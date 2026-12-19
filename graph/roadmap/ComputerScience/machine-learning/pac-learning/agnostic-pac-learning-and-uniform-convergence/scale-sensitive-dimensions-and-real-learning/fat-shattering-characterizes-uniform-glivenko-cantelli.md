# Fat-shattering dimension characterizes distribution-free uniform convergence of real-valued classes

A class of $[0,1]$-valued functions satisfies a distribution-free uniform law of large numbers exactly when its fat-shattering dimension is finite at every positive scale.

Let $X$ be a set and $F$ a class of functions $f : X \to [0,1]$, each measurable for a fixed $\sigma$-algebra on $X$, and permissible in the sense that all suprema over $F$ below are measurable (for instance $F$ countable). For $\gamma > 0$, points $x_1, \dots, x_d \in X$ are $\gamma$-shattered by $F$ if there are levels $r_1, \dots, r_d \in \mathbb{R}$ such that for every $b \in \{0,1\}^d$ some $f \in F$ has $f(x_i) \ge r_i + \gamma$ when $b_i = 1$ and $f(x_i) \le r_i - \gamma$ when $b_i = 0$. The fat-shattering dimension $\operatorname{fat}_F(\gamma) \in \mathbb{N} \cup \{\infty\}$ is the largest such $d$.

**Theorem (Alon-Ben-David-Cesa-Bianchi-Haussler).** The following are equivalent:

1. $F$ is a uniform Glivenko-Cantelli class: for every $\varepsilon > 0$,

$$
\lim_{n \to \infty} \sup_{P} P^{n}\Big( \sup_{f \in F} \Big| \frac{1}{n} \sum_{i=1}^{n} f(X_i) - \mathbb{E}_P f \Big| > \varepsilon \Big) = 0,
$$

where the outer supremum is over all probability measures $P$ on $X$ and $X_1, \dots, X_n$ are i.i.d. with law $P$;

2. $\operatorname{fat}_F(\gamma) < \infty$ for every $\gamma > 0$.

Moreover, there are absolute constants $c, C > 0$ such that, for $\varepsilon, \delta \in (0,1)$ and $d = \max(1, \operatorname{fat}_F(c\varepsilon)) < \infty$, the probability in item 1 is at most $\delta$ once $n \ge C \varepsilon^{-2}(d \log^2(d/\varepsilon) + \log(1/\delta))$.

## Expansion

Define $\gamma$-shattering, the fat-shattering dimension and its monotonicity in $\gamma$. The upper direction discretizes $F$ at scale $\gamma$ and proves an $L_\infty$ covering-number bound on $n$ points of the form $\log N \le C d \log^2(n/(d\gamma))$ via a combinatorial lemma generalizing Sauer-Shelah to $\{0, \dots, b\}$-valued functions, then applies double-sample symmetrization and a union bound over the cover. The lower direction builds, from arbitrarily large $\gamma$-shattered sets, distributions under which the empirical deviation stays above $\gamma/2$ with probability bounded away from zero. A good expansion adds the multiclass Sauer-type lemma and the $L_\infty$ covering bound as separate pages.

## Depends on

- [Uniform convergence property and eps-representative samples](../uniform-convergence-property-and-eps-representative-samples.md)
- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)
- [Double-sample symmetrization: ghost samples and coordinate swaps](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)
- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- Noga Alon, Shai Ben-David, Nicolo Cesa-Bianchi, David Haussler, *Scale-sensitive dimensions, uniform convergence, and learnability*, Journal of the ACM 44(4) (1997), Sections 2-4 (scale-sensitive Sauer-type lemma, covering-number bound and the uniform Glivenko-Cantelli characterization). <https://doi.org/10.1145/263867.263927>
