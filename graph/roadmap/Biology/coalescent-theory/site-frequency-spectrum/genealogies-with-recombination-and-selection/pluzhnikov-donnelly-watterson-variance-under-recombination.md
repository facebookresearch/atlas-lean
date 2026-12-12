# Pluzhnikov and Donnelly's variance of Watterson's estimator under recombination and optimal sequencing strategies

With recombination, the variance of Watterson's estimator of $\theta$ is $\theta/a_n$ plus a genealogical term that decreases from $\theta^2 b_n/a_n^2$ to $0$ as the locus recombination rate grows.

Let $n \ge 2$, $\theta \gt 0$ and $\rho \ge 0$ be the scaled mutation and recombination rates of a locus, modelled as the interval $[0,1]$ with mutations and crossovers spread uniformly. Let $S$ be the number of segregating sites, $a_n = \sum_{i=1}^{n-1} 1/i$, $b_n = \sum_{i=1}^{n-1} 1/i^2$, $\hat\theta_W = S/a_n$, and let $L(x)$ be the total branch length at position $x$ in units where $\mathbb E[L(x)] = 2a_n$.

**Theorem (Pluzhnikov and Donnelly, 1996).** Under the neutral coalescent with recombination,

$$
\operatorname{Var}(\hat\theta_W) = \frac{\theta}{a_n} + \frac{\theta^2}{a_n^2}\,f_n(\rho), \qquad f_n(\rho) = \frac{2}{\rho^2}\int_0^{\rho}(\rho - r)\,\kappa_n(r)\,dr,
$$

where $\kappa_n(r) = \tfrac14\operatorname{Cov}(L(0), L(r/\rho))$ is the covariance of total lengths at sites at scaled recombination distance $r$, with $\kappa_n(0) = b_n$ and $\kappa_n(r) \to 0$ as $r \to \infty$. The function $f_n$ decreases from $f_n(0) = b_n$ to $0$, which determines the optimal allocation between sample size and sequence length.

## Depends on

- [Variance of Watterson's estimator from the SFS](../covariances-of-the-site-frequency-spectrum/variance-watterson-kingman.md)
- [Covariance of coalescence times at two linked loci](../../two-locus-coalescent/two-locus-cov.md)

## Proof depends on

- [Two-locus ancestral process for n sequences](../../two-locus-coalescent/two-locus-ancestral-process-for-n-sequences.md)
- [Rate matrix of the two-locus coalescent](../../two-locus-coalescent/two-locus-rate.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Total branch lengths at two linked sites and their covariance under the two-locus coalescent.
2. Integration along the locus giving $\operatorname{Var}(S) = \theta a_n + \theta^2 f_n(\rho)$.
3. Limits and monotonicity of $f_n$, and optimisation of sampling designs.

## Sources

- [Pluzhnikov and Donnelly, *Optimal Sequencing Strategies for Surveying Molecular Genetic Diversity*, Genetics (1996)](https://doi.org/10.1093/genetics/144.3.1247)
