# MDI allocation prior: independence and agreement

This page is about the conditional prior that Multiple Dataset Integration (MDI) uses to couple the cluster allocations of each gene across several mixture models, one per dataset. It asks what the prior becomes when all association parameters are zero, and how the prior changes the chance that two datasets agree.

**Setting.** Genes $i = 1, \dots, n$ are observed in $K$ datasets, $x_{ik}$ being the measurement of gene $i$ in dataset $k$. Each dataset is a finite Dirichlet-multinomial allocation (DMA) mixture with the same number $N$ of components:

$$x_{ik} \mid c_{ik}, \theta \sim F(\theta_{c_{ik} k}), \qquad \theta_{ck} \sim G^{(0)}_k, \qquad \pi_{\cdot k} = (\pi_{1k}, \dots, \pi_{Nk}) \sim \mathrm{Dirichlet}(\alpha_k/N, \dots, \alpha_k/N),$$

where $F$ may differ between datasets (Gaussian process, multinomial, bag-of-words) and $c_{ik} \in \{1, \dots, N\}$ is the component allocation. Here $\theta_{ck}$ is the parameter vector of component $c$ in dataset $k$, $\theta$ is the collection of all of them, $G^{(0)}_k$ is the prior for the component parameters of dataset $k$, $\pi_{ck}$ is the mixture proportion of component $c$ in dataset $k$, $\pi$ is the collection of all mixture proportions, and $\alpha_k > 0$ is the mass parameter of dataset $k$. Multiple Dataset Integration (MDI) couples the allocations of each gene through the conditional prior

$$p(c_{i1}, \dots, c_{iK} \mid \pi, \Phi) \;\propto\; \prod_{k=1}^K \pi_{c_{ik} k} \prod_{k=1}^{K-1}\prod_{l=k+1}^K \bigl(1 + \phi_{kl}\, \mathbf{1}[c_{ik} = c_{il}]\bigr),$$

independently over genes, with association parameters $\phi_{kl} \ge 0$ for the $K(K-1)/2$ dataset pairs. Here $\mathbf{1}[\cdot]$ is the indicator function, equal to $1$ when its condition holds and $0$ otherwise, and $\Phi$ is the collection of all the $\phi_{kl}$. Component $c$ in dataset $k$ is identified with component $c$ in dataset $l$.

**Proposition.**

1. If all $\phi_{kl} = 0$, the allocations are independent across datasets and the model is $K$ independent DMA mixtures.
2. For $K = 2$, with $s = \sum_{c=1}^N \pi_{c1}\pi_{c2}$ (the chance of agreement under independence), the normalizing constant is $1 + \phi_{12}\, s$ and

$$\Pr(c_{i1} = c_{i2} \mid \pi, \phi_{12}) = \frac{(1 + \phi_{12})\, s}{1 + \phi_{12}\, s}.$$

This is non-decreasing in $\phi_{12}$, equals $s$ at $\phi_{12} = 0$, and tends to $1$ as $\phi_{12} \to \infty$ when $s > 0$. Each agreeing configuration has its prior weight multiplied by $1 + \phi_{12}$ relative to the independent case.

## Expansion

(1) is immediate because every coupling factor is $1$. (2): summing the unnormalized prior over $(c_1, c_2)$ gives $\sum_{c, c'} \pi_{c1}\pi_{c'2} + \phi_{12}\sum_c \pi_{c1}\pi_{c2} = 1 + \phi_{12} s$; the agreeing configurations carry weight $(1 + \phi_{12}) s$. The derivative of $(1 + \phi)s/(1 + \phi s)$ in $\phi$ has the sign of $s(1 - s) \ge 0$. Because components are matched by index across datasets, a finite $N$ is used rather than a Dirichlet process; $N$ is only an upper bound on the number of occupied clusters, which is inferred separately for each dataset. The posterior of $\phi_{kl}$ measures how similar the clustering structures of datasets $k$ and $l$ are.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani, D. L. Wild, "Bayesian correlated clustering to integrate multiple datasets", Bioinformatics 28 (2012) 3290–3297, Section 2.2 (Dependent component allocations), Eq. (3), <https://doi.org/10.1093/bioinformatics/bts595> (PMC3519452).
