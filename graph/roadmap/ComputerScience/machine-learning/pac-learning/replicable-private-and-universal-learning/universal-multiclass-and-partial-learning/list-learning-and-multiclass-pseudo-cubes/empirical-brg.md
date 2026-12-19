# The empirical BRG condition

Let $X,Y$ be measurable spaces, $\gamma \in \mathbb R$ and $0 \le \delta < 1$. Fix a labelled sample $S=((x_i,y_i))_{0 \le i < m}$ of length $m \in \mathbb N$ and write $X_S=\{x_i : 0 \le i < m\}$. A rule $W$ takes a list function $\mu : X_S \to Y^k$ and a labelled sample $T \in (X \times Y)^n$ to a hypothesis $W(\mu,T) : X \to Y$, for all nonnegative integers $k,n$.

The rule satisfies the **empirical better-than-random-guess (BRG) condition** for $S$ with margin $\gamma$ and failure bound $\delta$ if there exists a nonnegative integer $m_0$ such that the following holds for every probability distribution $p$ on the indices of $S$, every $k \ge 2$ and every $\mu : X_S \to Y^k$.

Draw $m_0$ examples independently using the image of $p$ under $i \mapsto (x_i,y_i)$. Under this product measure, the set of samples $T$ for which $h=W(\mu,T)$ fails the inequality

$$
\sum_{i=0}^{m-1} p_i\,\mathbf{1}[h(x_i)=y_i] \ge \left(\frac{1}{k}+\gamma\right) \sum_{i=0}^{m-1} p_i\,\mathbf{1}[y_i \in \mu(x_i)]
$$

must have outer measure at most $\delta$. Here $p_i$ is the mass of index $i$, $\mathbf{1}$ denotes the indicator and membership means that some list entry equals the label. When $m=0$ there is no such $p$, so the requirement is vacuous.

See [The empirical BRG condition with zero failure probability](empirical-brg-zero.md) for the case $\delta=0$ with measurable singletons.

## Sources

- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1.1, Definition 2, equation (2) and footnote 1, p. 3; [arXiv:2307.00642v1](https://arxiv.org/pdf/2307.00642v1), Definition 2, equation (2) and footnote 1, p. 3. The sample, lists and weighted inequality come from that definition. The failure parameter $\delta$ is added here; the paper specifies no failure allowance.
