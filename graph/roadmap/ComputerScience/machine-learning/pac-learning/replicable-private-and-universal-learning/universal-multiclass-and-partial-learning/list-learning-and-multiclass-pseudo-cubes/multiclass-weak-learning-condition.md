# Multiclass weak learnability relative to random guessing on lists

Let $X$ and $Y$ be measurable spaces, $H \subseteq Y^X$ a hypothesis class and $\gamma$ a real number. A learning rule $W$ takes a list function $\mu : X \to Y^k$ and a labelled sample $S \in (X \times Y)^m$ to a hypothesis $W(\mu,S) : X \to Y$, for all nonnegative integers $k,m$.

The rule satisfies the **better-than-random-guess (BRG) condition** with margin $\gamma$ for $H$ if there is a sample size function $m_0 : (0,1) \to \mathbb N$ with the following property. For every $0 < \delta < 1$, every $H$-realizable probability measure $D$ on $X \times Y$, every $k \ge 2$ and every $\mu : X \to Y^k$, draw $m_0(\delta)$ independent examples from $D$. Under the product measure $D^{m_0(\delta)}$, the set of samples $S$ for which $W(\mu,S)$ fails the BRG inequality with margin $\gamma$ on $D$ and lists $\mu$ has outer measure at most $\delta$. See [The BRG condition for a hypothesis](brg-hypothesis.md) for the inequality.

Here realizability means that some $h \in H$ has $D(\{(x,y) : h(x) \ne y\}) = 0$ (see [The realizable distribution family](../../../sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)). Sample sizes may be zero. If there is no realizable distribution, the requirement on samples is vacuous.

See also [The empirical BRG condition](empirical-brg.md), [The empirical BRG condition with zero failure probability](empirical-brg-zero.md) and [The binary case of the BRG condition](binary-brg.md).

## Sources

- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1.1, Definition 1, p. 3; [arXiv:2307.00642v1](https://arxiv.org/pdf/2307.00642v1), Definition 1, p. 3. The failure bound in terms of outer measure is the convention used here for the success guarantee.
