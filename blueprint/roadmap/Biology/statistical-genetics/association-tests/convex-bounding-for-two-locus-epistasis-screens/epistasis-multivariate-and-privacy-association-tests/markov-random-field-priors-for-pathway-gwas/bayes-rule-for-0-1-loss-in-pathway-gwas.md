# Bayes rule for 0-1 loss in pathway GWAS

This page concerns calling genes associated or not from their marginal posterior probabilities under a pathway Markov random field model for GWAS. It asks which calling rule minimizes the posterior expected number of wrong calls, with false positives and false negatives weighted equally.

**Model.** A pathway is an undirected graph $(V,E)$ on genes $1,\dots,N$. Each gene has an unknown label $x_i \in \{-1,1\}$ ($1$ = associated); $x = (x_1,\dots,x_N)$ and $I(\cdot)$ is the indicator function. The prior is a nearest-neighbour Gibbs measure of the form

$$\pi(x) = \frac{1}{Z(\Phi)} \exp\Big( h \sum_{i} I(x_i = 1) + \beta_0 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = -1) + \beta_1 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = 1) \Big),$$

with hyperparameters $\Phi = (h,\beta_0,\beta_1)$, fixed nonnegative edge weights $w_{ij}$ and normalizing constant $Z(\Phi)$ summing over all $2^N$ labelings. The data are gene-level statistics $y = (y_1,\dots,y_N)$, conditionally independent given $x$, with density $f_1$ if $x_i = 1$ and $f_0$ if $x_i = -1$; the posterior is $p(x \mid y) \propto \pi(x)\prod_i f_{x_i}(y_i)$, where $f_{x_i}$ is the density of $y_i$ given $x_i$.

A decision rule assigns each gene a call $\delta_i \in \{0,1\}$, where $\delta_i = 1$ calls gene $i$ associated. Its $0$–$1$ loss is the number of wrong calls, $\sum_i I\big(\delta_i \ne I(x_i = 1)\big)$, and the posterior expected $0$–$1$ loss is the expectation of this loss under $p(x \mid y)$.

**Proposition.** With marginal posterior probabilities $p_i = P(x_i = 1 \mid y)$, the rule $\delta_i = I(p_i > 1/2)$ minimizes the posterior expected $0$–$1$ loss.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Chen, J. Cho, H. Zhao, "Incorporating biological pathways via a Markov random field model in genome-wide association studies", PLoS Genetics 7(4):e1001353 (2011), Results, section "Making inference based on the posterior distribution", Eq. (5), <https://doi.org/10.1371/journal.pgen.1001353>, PMCID PMC3072362.
