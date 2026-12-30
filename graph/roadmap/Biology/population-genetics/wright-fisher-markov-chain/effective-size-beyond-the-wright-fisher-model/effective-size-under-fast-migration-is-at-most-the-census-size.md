# Under fast migration the effective size is at most the census size

A haploid population is divided into demes $i=1,\dots,d$. Deme $i$ has $Nc_i$ individuals, with relative sizes $c_i>0$ and a reference size $N$. Let $M=(M_{ij})$ be the backward migration matrix of one lineage: $M_{ij}$ is the probability that the parent of an individual in deme $i$ lives in deme $j$. Let $M$ be [irreducible](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md) and aperiodic, with [stationary law](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md) $p$. When lineages migrate independently and fast, [the sample genealogy with the deme labels collapsed converges to Kingman's coalescent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/separation-of-time-scales-fast-migration-gives-k.md) with pair rate $\rho=\sum_ip_i^2/c_i$ in units of $N$ generations. For this limiting genealogy let

$$
N_e=\frac N\rho=N\Bigl(\sum_{i=1}^d\frac{p_i^2}{c_i}\Bigr)^{-1}
$$

be the equivalent size: two lineages coalesce at the rate $1/N_e$ per generation, as in an unstructured haploid Wright–Fisher population of $N_e$ individuals when $N_e$ is an integer. In general $N_e$ is a positive real number, a scale for the rate and not the size of an actual population. Then

$$
N\min_ic_i\le N_e\le N\sum_{i=1}^dc_i .
$$

The right side is the total number of individuals, and $N_e$ is equal to it if and only if $\sum_ic_iM_{ij}=c_j$ for all $j$. This equation says that the backward migration matrix preserves the deme sizes in expectation: the expected number of individuals whose parent lives in deme $j$ is $Nc_j$, the size of deme $j$.

Migration with this last property is called conservative. So nonconservative fast migration makes the effective size smaller than the census size, although the limiting genealogy without the deme labels is that of an unstructured population.

## Depends on

- [Fast migration gives Kingman's coalescent with an effective population size](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/separation-of-time-scales-fast-migration-gives-k.md), for the pair rate
- [Irreducible stochastic matrix](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution of a finite Markov chain](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Weighted Cauchy–Schwarz inequality with its equality case](../../../../Algebra/not-yet-classified/sq-sum-abs-le-sum-sq-div-and-eq-iff.md)
- [Convergence to stationarity of an irreducible aperiodic chain on a countable state space](../../../../Probability/markov-chains/foster-lyapunov-criteria/convergence-of-aperiodic-countable-markov-chains.md), for the uniqueness of the stationary law

## Expansion

- Source check: compare with the effective population number in Nagylaki's article, and with Section 5.1 of Nordborg's article for the genealogy.

## Sources

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114, abstract, <https://doi.org/10.1007/BF00275916>, for the upper bound and its equality case in the diffusion limit of allele frequencies.
- M. Nordborg, The coalescent with partial selfing and balancing selection: an application of structured coalescent processes, in *Statistics in Molecular Biology and Genetics*, IMS Lecture Notes–Monograph Series 33 (1999), 56–76, Section 5.1, pp. 74–75. Open access at Project Euclid. <https://doi.org/10.1214/lnms/1215455547> (not read; unverified).
- The inequalities for the pair rate are derived here.
