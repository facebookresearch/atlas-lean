# Motif-count estimator is asymptotically unbiased

This page is about estimating how often a motif occurs in a network. The estimate comes from the subnetwork induced on nodes sampled uniformly at random, and it scales up the observed count. The page asks what the expected value of this scaled estimator is, and how that value behaves as the network grows.

**Model.** Let $G$ be a (directed or undirected) network on $n$ known nodes $1,\dots,n$ with adjacency matrix $A$, and let $\mathcal M$ be a motif on $m$ nodes. For a set $J$ of nodes, $A[J]$ is the submatrix of $A$ with the rows and columns indexed by $J$. Write the number of occurrences of $\mathcal M$ in $G$ as

$$N = \sum_{1\le i_1<\cdots<i_m\le n} f\big(A[\{i_1,\dots,i_m\}]\big),$$

where $f$ counts the occurrences of $\mathcal M$ on the induced submatrix. Each node is included independently with probability $p \in (0,1)$, $X_i \sim \mathrm{Bernoulli}(p)$, where $X_i = 1$ means that node $i$ is sampled. The observed network $G_{\mathrm{obs}}$ is the subgraph induced on the $n_{\mathrm{obs}} = \sum_i X_i$ sampled nodes. In it the motif count $\tilde N = \sum f(A[\{i_1,\dots,i_m\}])\,X_{i_1}\cdots X_{i_m}$ is observed exactly. The estimator scales by the ratio of the numbers of $m$-node subsets:

$$\hat N = \frac{\binom{n}{m}}{\binom{n_{\mathrm{obs}}}{m}}\,\tilde N \qquad (\hat N = 0 \text{ if } n_{\mathrm{obs}} < m).$$

Here $\mathbb E$ and $P$ denote expectation and probability over the node sampling $X_1,\dots,X_n$. When $G = G_n$ runs over a sequence of networks, with $G_n$ on $n$ nodes, the quantities $N$, $\tilde N$, $n_{\mathrm{obs}}$ and $\hat N$ are those of $G_n$, while $\mathcal M$, $m$ and $p$ stay fixed. The convergence $\mathbb E[\hat N]/N \to 1$ is exponentially fast in $n$ when there are constants $C$ and $c > 0$, not depending on $n$, such that $\big|\mathbb E[\hat N]/N - 1\big| \le C e^{-cn}$ for all large $n$.

**Theorem.** Fix a motif $\mathcal M$ on $m$ nodes and $p \in (0,1)$. For every directed or undirected network $G$ on $n$ nodes,

$$\mathbb E[\hat N] = N\cdot P\big(n_{\mathrm{obs}} \ge m\big) = N\Big(1 - \sum_{r=0}^{m-1}\binom{n}{r}p^r(1-p)^{n-r}\Big).$$

Now let $G = G_n$ run over a sequence of networks, $G_n$ on $n$ nodes, whose motif counts $N$ are positive for all large $n$; so $\hat N$ is asymptotically unbiased, $\mathbb E[\hat N]/N \to 1$ as $n \to \infty$, and the convergence is exponentially fast in $n$.

## Depends on

- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Proof depends on

- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Expansion

By linearity it suffices to treat one $m$-subset. Condition on its $m$ nodes being sampled, which has probability $p^m$. Then $n_{\mathrm{obs}} = m + Z$ with $Z \sim \mathrm{Binomial}(n-m,p)$, so

$$\mathbb E[\hat N] = N\binom{n}{m}p^m\,\mathbb E\Big[\binom{m+Z}{m}^{-1}\Big] = N\sum_{z=0}^{n-m}\binom{n}{m+z}p^{m+z}(1-p)^{n-m-z},$$

using $\binom{n}{m}\binom{n-m}{z} = \binom{n}{m+z}\binom{m+z}{m}$. The last sum is $P(\mathrm{Binomial}(n,p) \ge m)$. The notion of unbiasedness here refers to the network size growing, not to repeated samples from a fixed network.

## Sources

- N. H. Tran, K. P. Choi, L. Zhang, "Counting motifs in the human interactome", Nature Communications 4:2241 (2013), Results, "Estimating motif occurrences", Theorem 1 and equation (5), <https://doi.org/10.1038/ncomms3241>, PMCID PMC3741638.
