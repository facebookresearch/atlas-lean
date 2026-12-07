# Pathway Gibbs prior is an auto-logistic MRF

This page concerns the nearest-neighbour Gibbs prior on gene association labels over a pathway graph, used to bring pathway topology into GWAS. It asks how, under this prior, the label of one gene depends on the labels of the other genes when each edge weight is the sum of two node weights.

**Model.** A pathway is an undirected graph $(V,E)$ on genes $1,\dots,N$; $N_i$ is the neighbour set of gene $i$. Each gene has an unknown label $x_i \in \{-1,1\}$ ($1$ = associated); $x = (x_1,\dots,x_N)$, $x_{-i}$ denotes the labels of all genes other than $i$, $x_{N_i}$ the labels of the neighbours of $i$, and $I(\cdot)$ the indicator function. The prior is a nearest-neighbour Gibbs measure of the form

$$\pi(x) = \frac{1}{Z(\Phi)} \exp\Big( h \sum_{i} I(x_i = 1) + \beta_0 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = -1) + \beta_1 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = 1) \Big),$$

with hyperparameters $\Phi = (h,\beta_0,\beta_1)$, fixed nonnegative edge weights $w_{ij}$ and normalizing constant $Z(\Phi)$ summing over all $2^N$ labelings.

**Proposition.** Suppose the edge weights are $w_{ij} = w_i + w_j$ for node weights $w_i$. Then the prior is a Markov random field: $\pi(x_i \mid x_{-i}) = \pi(x_i \mid x_{N_i})$, and non-adjacent genes are conditionally independent given all others. Its full conditional is auto-logistic,
$$\log\frac{\pi(x_i = 1 \mid x_{N_i})}{\pi(x_i = -1 \mid x_{N_i})} = h + \beta_1 \sum_{j \in N_i} (w_i + w_j)\, I(x_j = 1) - \beta_0 \sum_{j \in N_i} (w_i + w_j)\, I(x_j = -1).$$

## Depends on

- [Local Markov property](../../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/local-markov.md)

## Proof depends on

- [Gibbs factorization implies the global Markov property](../../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/global-markov-of-gibbs-factorization.md)
- [Local Markov of global Markov](../../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/local-markov-of-global-markov.md)

## Expansion

In the ratio $\pi(x_i = 1, x_{-i})/\pi(x_i = -1, x_{-i})$ every term of the exponent not involving $i$ cancels, as does $Z(\Phi)$; only the field term and the edges at $i$ remain, which gives the auto-logistic form and the Markov property.

## Sources

- M. Chen, J. Cho, H. Zhao, "Incorporating biological pathways via a Markov random field model in genome-wide association studies", PLoS Genetics 7(4):e1001353 (2011), Materials and Methods, Proposition 1 with Eqs (7)–(8), and its proof in Text S1 (<https://doi.org/10.1371/journal.pgen.1001353.s003>), <https://doi.org/10.1371/journal.pgen.1001353>, PMCID PMC3072362. The source takes $w_i = d_i^{1/2}$, with $d_i$ the degree of gene $i$, a choice its proof of Proposition 1 in Text S1 does not use.
