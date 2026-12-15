# Joint density of the MDI model

For parameters $\psi = ((\pi_{\cdot k},
\theta_{\cdot k})_k, \Phi)$, allocations $c_{ik}$ and measurements $x_{ik}$ of $n$ genes, the
density $\prod_i q(c_{i\cdot}) \cdot \prod_i \prod_k f_k(x_{ik} \mid \theta_{c_{ik} k})$, where
$q(c_{i\cdot})$ is the MDI conditional prior probability of the allocations of gene $i$ given
$\pi$ and $\Phi$, and the product of these probabilities is read in $[0, \infty]$ through
$\max(\cdot, 0)$.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2, Eqs. (2)–(3).
