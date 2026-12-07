# Posterior of a pathway MRF prior is an MRF

This page concerns the posterior distribution of gene association labels when a pathway Gibbs prior is combined with conditionally independent gene-level statistics. It asks what neighbourhood structure the posterior has and how its conditional log odds relate to those of the prior.

**Model.** A pathway is an undirected graph $(V,E)$ on genes $1,\dots,N$; $N_i$ is the neighbour set of gene $i$. Each gene has an unknown label $x_i \in \{-1,1\}$ ($1$ = associated); $x = (x_1,\dots,x_N)$, $x_{-i}$ denotes the labels of all genes other than $i$, $x_{N_i}$ the labels of the neighbours of $i$, and $I(\cdot)$ the indicator function. The prior is a nearest-neighbour Gibbs measure of the form

$$\pi(x) = \frac{1}{Z(\Phi)} \exp\Big( h \sum_{i} I(x_i = 1) + \beta_0 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = -1) + \beta_1 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = 1) \Big),$$

with hyperparameters $\Phi = (h,\beta_0,\beta_1)$, fixed nonnegative edge weights $w_{ij}$ and normalizing constant $Z(\Phi)$ summing over all $2^N$ labelings. The data are gene-level statistics $y = (y_1,\dots,y_N)$, conditionally independent given $x$, with density $f_1$ if $x_i = 1$ and $f_0$ if $x_i = -1$; $f_{x_i}$ denotes the density of $y_i$ given $x_i$.

The prior conditional log odds of gene $i$ is $\log\big(\pi(x_i = 1 \mid x_{N_i})/\pi(x_i = -1 \mid x_{N_i})\big)$, given in closed form by [Pathway Gibbs prior is an auto-logistic MRF](pathway-gibbs-prior-is-an-auto-logistic-mrf.md) when $w_{ij} = w_i + w_j$. The posterior conditional log odds of gene $i$ is $\log\big(p(x_i = 1 \mid x_{-i}, y)/p(x_i = -1 \mid x_{-i}, y)\big)$. The posterior is a Markov random field on the graph when $p(x_i \mid x_{-i}, y)$ depends on $x_{-i}$ only through $x_{N_i}$.

**Proposition.** Suppose the edge weights are $w_{ij} = w_i + w_j$ for node weights $w_i$. Then the posterior $p(x \mid y) \propto \pi(x)\prod_i f_{x_i}(y_i)$ is also a Markov random field on the same graph, with conditional log odds equal to the prior conditional log odds plus the marginal log likelihood ratio $\log\big(f_1(y_i)/f_0(y_i)\big)$.

## Depends on

- [Local Markov property](../../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/local-markov.md)
- [Pathway Gibbs prior is an auto-logistic MRF](pathway-gibbs-prior-is-an-auto-logistic-mrf.md)

## Proof depends on

- [Pathway Gibbs prior is an auto-logistic MRF](pathway-gibbs-prior-is-an-auto-logistic-mrf.md)

## Expansion

Multiplying by the factorized likelihood adds a single-site term, so the posterior keeps the same neighbourhood structure, and its closed-form conditionals make the Gibbs sampler and ICM cheap.

## Sources

- M. Chen, J. Cho, H. Zhao, "Incorporating biological pathways via a Markov random field model in genome-wide association studies", PLoS Genetics 7(4):e1001353 (2011), Materials and Methods, section "The MRF property of the posterior distribution", Eqs (9)–(10), <https://doi.org/10.1371/journal.pgen.1001353>, PMCID PMC3072362. The source takes $w_i = d_i^{1/2}$, with $d_i$ the degree of gene $i$; its derivation of Eq. (9) uses only that the $y_i$ are conditionally independent given the labels, and no property of the densities $f_0$, $f_1$.
