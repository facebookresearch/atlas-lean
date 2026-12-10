# Closed-form variance of the link-count estimator

This page is about estimating the number of links in an undirected network. The estimate comes from the subnetwork induced on nodes sampled uniformly at random, and it scales up the observed number of links. The page asks which features of the network the variance of this scaled estimator depends on.

**Model.** Let $G$ be an undirected network on $n$ known nodes $1,\dots,n$ with adjacency matrix $A = [a_{ij}]$. Here $a_{ij} = 1$ if nodes $i$ and $j$ are linked, and $a_{ij} = 0$ otherwise. The link count is the motif count for a single link ($m = 2$):

$$N = \sum_{1\le i<j\le n} a_{ij}.$$

Each node is included independently with probability $p \in (0,1)$, $X_i \sim \mathrm{Bernoulli}(p)$, where $X_i = 1$ means that node $i$ is sampled. The observed network $G_{\mathrm{obs}}$ is the subgraph induced on the $n_{\mathrm{obs}} = \sum_i X_i$ sampled nodes. In it the link count $\tilde N = \sum_{i<j} a_{ij}\,X_iX_j$ is observed exactly. The estimator is

$$\hat N = \frac{\binom{n}{2}}{\binom{n_{\mathrm{obs}}}{2}}\,\tilde N \qquad (\hat N = 0 \text{ if } n_{\mathrm{obs}} < 2).$$

The variance $\operatorname{Var}(\hat N)$ is over the node sampling. Write $N_1 = N$ for the number of links of $G$. Write $N_2$ for the number of three-node paths of $G$, that is, of pairs of distinct links that share a node. So $N_2 = \sum_{j=1}^{n}\binom{d_j}{2}$, where $d_j = \sum_i a_{ij}$ is the degree of node $j$.

**Lemma.** If $G$ is undirected, then for the link count ($m = 2$) the variance of $\hat N$ has a closed form in the numbers of links and three-node paths of $G$, $N_1$ and $N_2$.

## Depends on

None.

## Proof depends on

- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Sources

- N. H. Tran, K. P. Choi, L. Zhang, "Counting motifs in the human interactome", Nature Communications 4:2241 (2013), Results, "Estimating motif occurrences", closed-form variance expression for estimator (1) applied to the number of links (derived in Supplementary Methods), <https://doi.org/10.1038/ncomms3241>, PMCID PMC3741638.
