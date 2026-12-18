# Barton and Etheridge's relation between reproductive value and long-term genetic contribution

Given the pedigree, an individual's expected genetic contribution equals its pedigree contribution; under biparental Wright-Fisher reproduction this is a bounded martingale converging to the individual's reproductive value.

Consider a diploid population of $N$ individuals per generation in which each individual of generation $t+1$ has two parents chosen independently and uniformly from generation $t$. For an individual $i$ of generation $0$ and an individual $j$ of generation $t$, let $w_{i,j}(t)$ be the probability that a gene of $j$, traced back through the pedigree choosing each parent with probability $1/2$ at every step, comes from $i$; let $w_i(t) = N^{-1}\sum_jw_{i,j}(t)$, and let $X_i(t)$ be the realised fraction of the genome of generation $t$ that is inherited from $i$.

**Theorem (Barton and Etheridge, 2011).** For every $t$, $\mathbb E[X_i(t) \mid \text{pedigree}] = w_i(t)$. Moreover $(w_i(t))_{t \ge 0}$ is a martingale with respect to the pedigree filtration, so almost surely

$$
N\,w_i(t) \xrightarrow[t \to \infty]{} R_i, \qquad \max_j\bigl|w_{i,j}(t) - w_i(t)\bigr| \to 0, \qquad \sum_iR_i = N,
$$

where $R_i$ is the reproductive value of $i$, the expected number of copies of each of its genes passed to distant generations conditional on its pedigree. The source shows, analytically and by simulation, that $R_i$ is essentially determined within about ten generations independently of $N$, that the probability that a gene of $i$ survives is proportional to $R_i$, and that conditionally on survival the distribution of the number of surviving copies after a few tens of generations is the same for all individuals. Convergence of $w_i(t)$ is a property of this random pedigree model and fails for suitably constructed fixed pedigrees.

## Depends on

- [Reproductive Value](../../../population-dynamics/life-tables/reproductive-value.md)
- [Kinship coefficient by Malécot's recursion](../../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)

## Proof depends on

- [The $L^p$ martingale convergence theorem](../../../../Probability/martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md)
- [Genealogies within a fixed pedigree](../../../coalescent-theory/structured-coalescent/fixed-pedigree-versus-averaged-genealogy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pedigree contributions $w_{i,j}(t)$ as absorption probabilities of a random walk on the pedigree, and the identity $\mathbb E[X_i(t) \mid \text{pedigree}] = w_i(t)$ by Mendelian segregation.
2. The martingale property of $w_i(t)$ under uniform parent choice, martingale convergence, and equalisation of the individual contributions.
3. Reproductive value, the survival probability of a neutral gene and the distribution of surviving copies, including partial selfing, subdivision and background selection.

## Sources

- [Barton and Etheridge, *The Relation Between Reproductive Value and Genetic Contribution*, Genetics (2011)](https://doi.org/10.1534/genetics.111.127555)
