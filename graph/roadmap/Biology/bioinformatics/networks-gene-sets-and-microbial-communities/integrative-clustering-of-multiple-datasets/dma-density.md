# Joint density of one DMA mixture

For dataset $k$ with parameters
$(\pi_{\cdot k}, \theta_{\cdot k})$, allocations $c_{1k}, \dots, c_{nk}$ and measurements
$x_{1k}, \dots, x_{nk}$, the density
$\prod_i \pi_{c_{ik} k} \cdot \prod_i f_k(x_{ik} \mid \theta_{c_{ik} k})$, where the product of
the proportions is read in $[0, \infty]$ through $\max(\cdot, 0)$.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1, Eq. (2).
