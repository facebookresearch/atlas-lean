# Agnostic active learning (A^2)

Balcan, Beygelzimer and Langford gave the first active learning algorithm that is correct in the agnostic setting, achieving error close to that of the best hypothesis while sometimes using exponentially fewer labels than passive learning.

**Theorem (Balcan–Beygelzimer–Langford, 2009).** Let $H$ be a hypothesis class of VC dimension $d < \infty$ over $X$, let $D$ be a distribution on $X \times \{0,1\}$ with marginal $D_X$, and assume that $\nu = \min_{h \in H}\mathrm{err}_D(h)$ is attained (for example, $H$ finite). The algorithm $A^2$, given $0 < \varepsilon, \delta < 1$, draws unlabeled points from $D_X$, requests labels of some of them, and with probability at least $1 - \delta$ (over all randomness) outputs $h \in H$ with $\mathrm{err}_D(h) \le \nu + \varepsilon$, for every such $D$. Its label complexity is analysed through the disagreement coefficient on the linked page; in particular, for thresholds on $\mathbb{R}$ with a continuous marginal and noise rate $\nu$ small compared with $\varepsilon$, it requests a number of labels polylogarithmic in $1/\varepsilon$ and $1/\delta$, exponentially fewer than passive learning.

## Expansion

$A^2$ maintains a version space $V_i \subseteq H$ and its region of disagreement $\mathrm{DIS}(V_i)$. In each round it samples points from $D_X$ conditioned on $\mathrm{DIS}(V_i)$ (by rejection sampling), requests their labels, and computes uniform-convergence confidence intervals for the error of each $h \in V_i$ conditioned on the disagreement region; hypotheses whose lower bound exceeds the smallest upper bound are eliminated. Since all hypotheses in $V_i$ agree outside $\mathrm{DIS}(V_i)$, eliminations based on conditional errors are safe, and the optimum $h^*$ is never eliminated with high probability. The algorithm stops when the disagreement mass times the width of the confidence intervals is below $\varepsilon$ (in particular immediately if the disagreement mass is $0$). For thresholds, the disagreement region halves in mass every round with high probability when $\nu$ is small, giving the logarithmic bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Version spaces, disagreement regions and conditional sampling by rejection.
- Uniform-convergence confidence intervals for conditional error rates.
- The elimination rule and the stopping criterion based on the disagreement mass.

## Depends on

- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)
- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Sources

- M.-F. Balcan, A. Beygelzimer and J. Langford, "Agnostic active learning", Journal of Computer and System Sciences 75(1) (2009), 78–89, [doi:10.1016/j.jcss.2008.07.003](https://doi.org/10.1016/j.jcss.2008.07.003) (correctness of $A^2$, its worst-case label complexity, and the threshold example).
