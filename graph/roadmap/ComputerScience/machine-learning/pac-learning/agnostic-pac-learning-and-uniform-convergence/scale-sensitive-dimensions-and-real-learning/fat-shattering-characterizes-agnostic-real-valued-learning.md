# Fat-shattering characterizes agnostic learnability of real-valued functions

A class of $[0,1]$-valued functions is agnostically learnable under squared loss exactly when its fat-shattering dimension is finite at every scale.

Let $F$ be a permissible class of measurable functions $X \to [0,1]$ with fat-shattering function $\operatorname{fat}_F(\gamma)$. $F$ is agnostically learnable if there is a map $m(\varepsilon, \delta) < \infty$ and an algorithm returning measurable functions $h : X \to [0,1]$ such that for all $\varepsilon, \delta \in (0,1)$ and every distribution $P$ of $(X, Y)$ on $X \times [0,1]$, from $m(\varepsilon,\delta)$ i.i.d. samples, with probability at least $1 - \delta$,

$$
\mathbb{E}_P(h(X) - Y)^2 \le \inf_{f \in F}\mathbb{E}_P(f(X) - Y)^2 + \varepsilon .
$$

**Theorem (Bartlett-Long-Williamson, agnostic case).** (i) If $\operatorname{fat}_F(\gamma) < \infty$ for every $\gamma > 0$, then $F$ is agnostically learnable, by any algorithm returning an $\varepsilon/4$-approximate empirical squared-loss minimizer over $F$. (ii) Conversely, if $F$ is agnostically learnable, then $\operatorname{fat}_F(\gamma) < \infty$ for every $\gamma > 0$. The source also proves analogous characterizations, including polynomial sample complexity, for observations corrupted by independent noise satisfying its restrictions; those are not restated here.

## Expansion

For (i), the loss class $\{(x,y) \mapsto (f(x) - y)^2\}$ is $2$-Lipschitz in $f(x)$, so its empirical $L_1$ covering numbers are controlled by those of $F$, which the fat-shattering dimension bounds; the uniform Glivenko-Cantelli property then makes approximate empirical risk minimization succeed. For (ii), the source builds, from a $\gamma$-shattered set and its witness levels, a family of distributions on $X \times [0,1]$ whose labels are randomized so that a small sample carries little information about which pattern is in force, while every hypothesis that is $\varepsilon$-good for many of them would have to decode the pattern; noise-free labels cannot be used for this, since a single real-valued label can encode the whole pattern. A good expansion adds the covering-number bound for the loss class and the randomized-label construction.

## Depends on

- [Fat-shattering dimension characterizes distribution-free uniform convergence of real-valued classes](fat-shattering-characterizes-uniform-glivenko-cantelli.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Fat-shattering dimension characterizes distribution-free uniform convergence of real-valued classes](fat-shattering-characterizes-uniform-glivenko-cantelli.md)
- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)

## Sources

- Peter L. Bartlett, Philip M. Long, Robert C. Williamson, *Fat-shattering and the learnability of real-valued functions*, Journal of Computer and System Sciences 52(3) (1996), agnostic characterization theorem (Section 5) with the noisy-observation results of Sections 3-4 cited as context. <https://doi.org/10.1006/jcss.1996.0033>
