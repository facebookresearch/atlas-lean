# The Griffiths–Tavaré sampling recursion

Let $K \ge 1$ be an integer, $\theta \ge 0$ a real number and $\Gamma=(\gamma_{ij})$ a row-stochastic matrix on the types $1,\ldots,K$. For each sample size $n \ge 1$, take Kingman's coalescent with rate one per pair. Give the root a type drawn independently of the genealogy from a fixed probability vector $\pi^*$. Both daughters inherit the parent type at a split. Conditional on the tree, put independent Poisson processes of rate $\theta/2$ on its branches, independently of the root type. At each mutation mark on a lineage of type $i$, use a fresh independent draw from row $i$ of $\Gamma$: the new type is $j$ with probability $\gamma_{ij}$, allowing $j=i$.

For a vector $\mathbf n=(n_1,\ldots,n_K)$ of nonnegative integers with $|\mathbf n|=\sum_i n_i=n$, let $q(\mathbf n)$ be the probability of exactly $n_i$ sampled genes of each type $i$, irrespective of order. Write $\mathbf e_i$ for the $i$th unit vector. For $n \ge 2$ the first event backwards is a mutation with probability $\theta/(n+\theta-1)$ and a coalescence otherwise. The count probabilities satisfy

$$q(\mathbf n) = \frac{\theta}{n + \theta - 1}\Bigl[\sum_{i=1}^K \frac{n_i}{n}\gamma_{ii}\,q(\mathbf n) + \sum_{i \ne j,\ n_j > 0}\frac{n_i + 1}{n}\gamma_{ij}\,q(\mathbf n + \mathbf e_i - \mathbf e_j)\Bigr] + \frac{n - 1}{n + \theta - 1}\sum_{j:\ n_j > 0}\frac{n_j - 1}{n - 1}\,q(\mathbf n - \mathbf e_j),$$

with boundary conditions $q(\mathbf e_i) = \pi_i^*$, the probability that the most recent common ancestor has type $i$ (Tavaré 2004, Theorem 9.1, eqs. (9.3.1)–(9.3.2)). For each $n \ge 2$, given the probabilities at smaller sample sizes, the linear system for all $q(\mathbf m)$ with $|\mathbf m|=n$ is non-singular and determines those probabilities uniquely.

## Remarks

The source's claims beyond the statement above.

The infinite-alleles analogue is the recursion for the [Ewens sampling formula](../../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md) (Tavaré 2004, Sec. 3.5). For Monte Carlo evaluation of the likelihood and importance sampling over histories, see Tavaré (2004), §9.3, p. 126 and §6.7, eqs. (6.7.3)–(6.7.7).

## Depends on

- [Kingman genealogy with Poisson mutation counts on its branches](../../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md)
- [Row conditions for a stochastic matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/stochastic-and-doubly-stochastic-matrices/testing-row-stochasticity-by-row-sums/the-row-conditions-for-a-stochastic-matrix.md)
- [Law of the leaf types given the root distribution and edge matrices](../../../../phylogenetics/phylogenetic-invariants/general-markov-flattening/leaf-dist.md)
- [Sample type counts](../../../multiple-merger-coalescents/site-frequency-spectrum-under-coalescents/sample-counts.md)

## Proof depends on

- [Conditional law of the mutation counts given the genealogy](../../pairwise-differences-under-poisson-mutation/has-cond-distrib-kingman-tree-mutation-m.md)
- [Competing exponential clocks](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [Mutation-first probability for the two clocks at a level when $\theta > 0$](../../../../population-genetics/allelic-diversity-and-sampling-formulas/allele-counts-and-the-coalescent-with-killing/measure-real-mutation-first.md)
- [Memorylessness of the exponential law](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Exchangeable distributions of labelled types](../../../../bioinformatics/statistical-models-of-genomic-data/allelic-imbalance-overdispersion/exchangeable-distributions.md)
- [Invertibility of $I-cP$ for row-stochastic $P$ and $|c|<1$](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-unit-one-sub-smul-of-mem-row-stochast.md)

## Sources

- Original result: R. C. Griffiths and S. Tavaré, Ancestral inference in population genetics, Statist. Sci. 9 (1994), 307–319. <https://doi.org/10.1214/ss/1177010378> The recursion follows Tavaré (2004), Theorem 9.1.
- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188.
  Read 24 December 2026: §6.6 and pp. 120–121 for the mutation model; §9.3, p. 125, Theorem 9.1 and the paragraph immediately after its proof for the recursion, boundary conditions and non-singularity; §3.5, eqs. (3.5.2)–(3.5.3) for the infinite-alleles comparison.
