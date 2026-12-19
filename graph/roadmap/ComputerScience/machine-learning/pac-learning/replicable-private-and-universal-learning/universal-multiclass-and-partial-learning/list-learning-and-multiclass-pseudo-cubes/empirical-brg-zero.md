# The empirical BRG condition with zero failure probability

Let $X$ and $Y$ be measurable spaces in which every singleton is measurable. Let $\gamma \in \mathbb R$, let $S=((x_i,y_i))_{0 \le i < m}$ be a labelled sample of length $m \ge 0$, and put $X_S=\{x_i : 0 \le i < m\}$. For all nonnegative integers $k,n$, the rule $W$ takes lists $\mu : X_S \to Y^k$ and a sample $T \in (X \times Y)^n$ to a hypothesis $W(\mu,T) : X \to Y$.

Then $W$ satisfies [The empirical BRG condition](empirical-brg.md) for $S$ with margin $\gamma$ and failure bound $\delta=0$ if and only if there exists a nonnegative integer $m_0$ with the following property.

For every probability distribution $p$ on the indices of $S$, every $k \ge 2$, every $\mu : X_S \to Y^k$ and every sequence of indices $(j_\ell)_{0 \le \ell < m_0}$ with $p_{j_\ell}>0$ for all $\ell$, take $T=((x_{j_\ell},y_{j_\ell}))_{0 \le \ell < m_0}$. The hypothesis $h=W(\mu,T)$ satisfies

$$
\sum_{i=0}^{m-1} p_i\,\mathbf{1}[h(x_i)=y_i] \ge \left(\frac{1}{k}+\gamma\right) \sum_{i=0}^{m-1} p_i\,\mathbf{1}[y_i \in \mu(x_i)].
$$

Here $p_i$ is the mass of index $i$, $\mathbf{1}$ is the indicator and $y_i \in \mu(x_i)$ means that the label occurs in the list. Indices may repeat. If $m=0$ there is no such distribution; if $m_0=0$ the sequence is empty.

## Sources

- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1.1, Definition 2, equation (2) and footnote 1, p. 3; [arXiv:2307.00642v1](https://arxiv.org/pdf/2307.00642v1), Definition 2, equation (2) and footnote 1, p. 3, for the sampling rule and weighted inequality. The equivalence with the condition on all positive-mass draws is derived here.
