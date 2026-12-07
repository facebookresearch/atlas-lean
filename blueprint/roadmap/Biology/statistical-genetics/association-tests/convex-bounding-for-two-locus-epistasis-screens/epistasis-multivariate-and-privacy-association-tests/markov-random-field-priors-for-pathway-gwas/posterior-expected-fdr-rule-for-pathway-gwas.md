# Posterior expected FDR rule for pathway GWAS

This page concerns calling genes associated from their marginal posterior probabilities under a pathway Markov random field model for GWAS. It asks how many of the top-ranked genes to call so that the posterior expected false discovery rate stays below a chosen level.

**Model.** A pathway is an undirected graph $(V,E)$ on genes $1,\dots,N$. Each gene has an unknown label $x_i \in \{-1,1\}$ ($1$ = associated); $x = (x_1,\dots,x_N)$ and $I(\cdot)$ is the indicator function. The prior is a nearest-neighbour Gibbs measure of the form

$$\pi(x) = \frac{1}{Z(\Phi)} \exp\Big( h \sum_{i} I(x_i = 1) + \beta_0 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = -1) + \beta_1 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = 1) \Big),$$

with hyperparameters $\Phi = (h,\beta_0,\beta_1)$, fixed nonnegative edge weights $w_{ij}$ and normalizing constant $Z(\Phi)$ summing over all $2^N$ labelings. The data are gene-level statistics $y = (y_1,\dots,y_N)$, conditionally independent given $x$, with density $f_1$ if $x_i = 1$ and $f_0$ if $x_i = -1$; the posterior is $p(x \mid y) \propto \pi(x)\prod_i f_{x_i}(y_i)$, where $f_{x_i}$ is the density of $y_i$ given $x_i$.

A decision rule calls gene $i$ associated when $\delta_i = 1$ and not when $\delta_i = 0$. Its false discovery rate is the fraction of called genes that have label $-1$, $\sum_i \delta_i I(x_i = -1)/\max\big(1, \sum_i \delta_i\big)$, and the posterior expected false discovery rate is its expectation under $p(x \mid y)$. The level $\alpha \in (0,1)$ is the target bound, and $p_{(l)}$ is the $l$-th largest of the marginal posterior probabilities.

**Proposition.** With marginal posterior probabilities $p_i = P(x_i = 1 \mid y)$, to keep the posterior expected false discovery rate at most $\alpha$, sort $p_{(1)} \ge p_{(2)} \ge \cdots$ and call the top $k$ genes for the largest $k$ with $\frac1k \sum_{l=1}^k (1 - p_{(l)}) \le \alpha$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The FDR rule uses that $\sum_{l\le k} (1-p_{(l)})$ is the posterior expected number of false discoveries among the top $k$.

## Sources

- M. Chen, J. Cho, H. Zhao, "Incorporating biological pathways via a Markov random field model in genome-wide association studies", PLoS Genetics 7(4):e1001353 (2011), Results, section "Making inference based on the posterior distribution", Eq. (6), <https://doi.org/10.1371/journal.pgen.1001353>, PMCID PMC3072362.
