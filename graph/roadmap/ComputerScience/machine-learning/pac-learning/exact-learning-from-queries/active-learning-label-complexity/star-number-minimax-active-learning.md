# Star number characterizes minimax active label complexity

Hanneke and Yang showed that the star number of a concept class determines the minimax label complexity of realizable active learning, up to logarithmic factors and the VC dimension.

**Theorem (Hanneke–Yang, 2015).** For a concept class $C$ over $X$, the star number $\mathfrak{s}$ is the largest integer $s$ (or $\infty$) such that there are distinct $x_1, \ldots, x_s \in X$ and $h_0, h_1, \ldots, h_s \in C$ such that for every $i$, $h_i(x_i) \ne h_0(x_i)$ and $h_i(x_j) = h_0(x_j)$ for all $j \ne i$. Let $C$ have VC dimension $d$ and assume $|C| \ge 3$. For $\varepsilon, \delta \in (0, 1)$ let $\Lambda(\varepsilon, \delta)$ be the realizable-case minimax label complexity: the smallest number of label requests with which some active learner (with unlimited unlabeled examples) outputs, for every distribution and every target in $C$, a classifier of error at most $\varepsilon$ with probability at least $1 - \delta$. Then for all $\varepsilon \in (0, 1/9)$ and $\delta \in (0, 1/3)$,

$$
\Lambda(\varepsilon, \delta) \ge c\,\max\Bigl\{\min\Bigl\{\mathfrak{s}, \frac1\varepsilon\Bigr\},\ d,\ \mathrm{Log}\Bigl(\min\Bigl\{\frac1\varepsilon, |C|\Bigr\}\Bigr)\Bigr\},
$$

$$
\Lambda(\varepsilon, \delta) \le C'\,\min\Bigl\{\mathfrak{s},\ \frac{d}{\varepsilon},\ \frac{\mathfrak{s}d}{\mathrm{Log}(\mathfrak{s})}\Bigr\}\,\mathrm{Log}\Bigl(\frac1\varepsilon\Bigr),
$$

for absolute constants $c, C' > 0$, where $\mathrm{Log}(x) = \max(\ln x, 1)$. In particular, for fixed $d$ and $\delta$, active learning achieves label complexity polylogarithmic in $1/\varepsilon$ for every distribution if and only if $\mathfrak{s} < \infty$.

## Expansion

Lower bound in $\min\{\mathfrak{s}, 1/\varepsilon\}$: take a star configuration $x_1, \ldots, x_s$ with $s \le \min\{\mathfrak{s}, 1/(2\varepsilon)\}$, the distribution uniform on the $x_i$ (each of mass greater than $\varepsilon$), and target either $h_0$ or a uniformly random $h_i$; a learner that queries fewer than $s/2$ of the points cannot detect which $h_i$ (if any) is the target with probability above $3/4$, and mislabeling one point costs error greater than $\varepsilon$. The terms $d$ and $\mathrm{Log}(\min\{1/\varepsilon, |C|\})$ come from shattered sets and from counting. The upper bounds analyze disagreement-based (CAL-type) learners: the star number bounds the disagreement coefficient by $\min\{\mathfrak{s}, 1/\varepsilon\}$, and a separate compression argument gives the $\mathfrak{s}d/\mathrm{Log}(\mathfrak{s})$ term.

Key unstated prerequisites needed before this node is ready for formalization:

- The star number and its relation to the disagreement coefficient and to version-space compression.
- Minimax label complexity in the realizable case.
- Lower-bound constructions on star configurations with point masses above $\varepsilon$.

## Depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Proof depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)
- [Dual Helly number of a concept class](../../replicable-private-and-universal-learning/universal-multiclass-and-partial-learning/optimal-pac-learners-beyond-uniform-convergence/dual-helly-number.md)
- [Cohn–Atlas–Ladner disagreement-based selective sampling](disagreement-based-active-learning.md)

## Sources

- S. Hanneke and L. Yang, "Minimax analysis of active learning", Journal of Machine Learning Research 16 (2015), 3487–3602, [jmlr.org](https://jmlr.org/papers/v16/hanneke15a.html) (Section 3, Theorem 3 for the realizable case).
