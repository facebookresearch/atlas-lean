# treeSeg overestimation control of active nodes

This page concerns treeSeg, a multiscale estimator of the number of active nodes for binary traits observed at the leaves of a fixed rooted binary tree. It asks how often the estimate can exceed the true number of active nodes, uniformly over signals whose segments are not too short, as the number of leaves grows.

Let $T$ be a fixed rooted binary tree with leaves $1,\dots,n$ (ordered consistently with $T$, independently of the data) and let $\mathrm{Off}(v)$ be the leaves below node $v$. At each leaf one observes an independent trait $Y_i \sim \mathrm{Bern}(p_i)$, a Bernoulli variable with success probability $p_i$, where

$$p \in \mathcal{S}(T) = \Big\{ \big(p_0 + \textstyle\sum_{j=1}^{k} c_j \mathbb{1}\{i \in \mathrm{Off}(v_j)\}\big)_{i=1}^n \in [0,1]^n \Big\};$$

here $p_0$ is the success probability at the root, $c_1,\dots,c_k$ are real shifts, and $\mathbb{1}\{\cdot\}$ is the indicator function. The nodes $v_1,\dots,v_k$ are **active nodes** (clades where the success probability shifts), each assumed to have at least one descendant leaf attaining its own probability, and $k(p)$ is their number. A **segment** of $p$ is a maximal run of consecutive leaves on which $p$ is constant. For a fixed minimal scale $\lambda > 0$, $\mathcal{S}_\lambda$ is the set of $p \in \mathcal{S}(T)$ all of whose segments contain at least $n\lambda$ leaves.

For a candidate $p$, let $T_i^j$ be the local log-likelihood-ratio statistic for "all $p_i, \dots, p_j$ equal the candidate's constant value" on each run of leaves $[i,j]$ inside a subtree where the candidate is constant, that is

$$T_i^j = \sum_{l=i}^{j} \big( \ell(\bar Y_{ij}, Y_l) - \ell(p_i, Y_l) \big), \qquad \ell(q,y) = y \log q + (1-y)\log(1-q),$$

with $\bar Y_{ij}$ the mean of $Y_i,\dots,Y_j$. Define the multiscale statistic

$$T_n(p, Y) = \max_{[i,j]} \Big( \sqrt{2T_i^j} - \mathrm{pen}\big(\tfrac{j-i+1}{n}\big) \Big), \qquad \mathrm{pen}(x) = \sqrt{2\log(e/x)} .$$

Let $B$ be a standard Brownian motion and $M = \sup_{0 \le s < t \le 1} \big( |B(t)-B(s)|/\sqrt{t-s} - \sqrt{2\log(e/(t-s))} \big)$. For a significance level $\alpha \in (0,1)$, $q_{1-\alpha}$ is the $(1-\alpha)$-quantile of $M$, so $\Pr(M > q_{1-\alpha}) = \alpha$; it does not depend on the signal. **treeSeg** estimates the number of active nodes by

$$\hat k = \min\{k(p) : p \in \mathcal{S},\ T_n(p,Y) \le q_{1-\alpha}\}.$$

$\Pr$ denotes probability when the traits are drawn with success vector $p$.

**Theorem.** For fixed minimal scale $\lambda > 0$, $\limsup_{n\to\infty} \sup_{p \in \mathcal{S}_\lambda} \Pr\big(\hat k > k(p)\big) \le \alpha$.

## Depends on

- [Standard real Brownian motion](../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)

## Proof depends on

- [Standard real Brownian motion](../../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)

## Expansion

Because a node could shift its clade's probability by an arbitrarily small amount, the existence of an extra active node can never be excluded. The method therefore reports the fewest active nodes compatible with the data at level $\alpha$, so that every reported clade is present with probability at least $1-\alpha$. The scale penalty balances short and long segments so that the maximum is equally likely to occur at every scale, which makes the limit distribution independent of the unknown signal. The construction extends the SMUCE multiscale change-point estimator from totally ordered sequences to tree-indexed data.

## Sources

- M. Behr, M. A. Ansari, A. Munk and C. Holmes, "Testing for dependence on tree structures", Proceedings of the National Academy of Sciences 117 (2020), Methods, Theorem 1, <https://doi.org/10.1073/pnas.1912957117>, PMCID: PMC7211961.
- K. Frick, A. Munk and H. Sieling, "Multiscale change point inference", Journal of the Royal Statistical Society, Series B 76 (2014), 495–580, Section 2, <https://doi.org/10.1111/rssb.12047>.
