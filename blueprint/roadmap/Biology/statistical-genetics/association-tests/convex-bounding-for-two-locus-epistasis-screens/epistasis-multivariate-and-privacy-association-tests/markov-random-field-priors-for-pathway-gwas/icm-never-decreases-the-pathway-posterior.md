# ICM never decreases the pathway posterior

This page concerns iterated conditional modes (ICM), a coordinate-wise search for a high-probability labeling under the posterior of a pathway Markov random field model for GWAS. It asks how the posterior probability of the current labeling behaves along the ICM iterations and where they end.

**Model.** A pathway is an undirected graph $(V,E)$ on genes $1,\dots,N$. Each gene has an unknown label $x_i \in \{-1,1\}$ ($1$ = associated); $x = (x_1,\dots,x_N)$, $x_{-i}$ denotes the labels of all genes other than $i$, and $I(\cdot)$ is the indicator function. The prior is a nearest-neighbour Gibbs measure of the form

$$\pi(x) = \frac{1}{Z(\Phi)} \exp\Big( h \sum_{i} I(x_i = 1) + \beta_0 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = -1) + \beta_1 \sum_{(i,j)\in E} w_{ij}\, I(x_i = x_j = 1) \Big),$$

with hyperparameters $\Phi = (h,\beta_0,\beta_1)$, fixed nonnegative edge weights $w_{ij}$ and normalizing constant $Z(\Phi)$ summing over all $2^N$ labelings. The data are gene-level statistics $y = (y_1,\dots,y_N)$, conditionally independent given $x$, with density $f_1$ if $x_i = 1$ and $f_0$ if $x_i = -1$, both positive at the observed values. The posterior is $p(x \mid y) \propto \pi(x)\prod_i f_{x_i}(y_i)$, where $f_{x_i}$ is the density of $y_i$ given $x_i$; it is positive for every labeling, and $p(x_i \mid x_{-i}, y)$ is its conditional for gene $i$.

**Iterated conditional modes.** Starting from a labeling $x$, ICM visits the genes $1,\dots,N$ in turn, sweep after sweep. At gene $i$ it replaces $x_i$ by the maximizer over $x_i \in \{-1,1\}$ of $p(x_i \mid x_{-i}, y)$, with the other labels held at their current values. When both labels maximize it (a tie), the maximizer is taken to be the current label, so a label changes only when the new label has strictly larger conditional probability. ICM converges when, after finitely many updates, the labeling no longer changes. A local maximum of the posterior is a labeling whose posterior probability no change of a single label increases.

**Proposition.** Let ties be broken in favour of the current label, as above. Iterated conditional modes, which sets each $x_i$ in turn to the maximizer of $p(x_i \mid x_{-i}, y)$, never decreases $p(x \mid y)$ and so converges to a local maximum of the posterior.

## Depends on

None.

## Proof depends on

None.

## Expansion

The ICM step maximizes $p(x_i \mid x_{-i},y)$ while $p(x_{-i} \mid y)$ is unchanged, so the joint posterior is monotone.

## Sources

- M. Chen, J. Cho, H. Zhao, "Incorporating biological pathways via a Markov random field model in genome-wide association studies", PLoS Genetics 7(4):e1001353 (2011), Results, section "Making inference based on the posterior distribution", discussion after Eq. (4), <https://doi.org/10.1371/journal.pgen.1001353>, PMCID PMC3072362.
