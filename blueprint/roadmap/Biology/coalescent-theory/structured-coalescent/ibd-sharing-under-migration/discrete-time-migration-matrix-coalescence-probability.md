# Coalescence probability under a discrete-time migration matrix

Let two subpopulations have sizes $N_1(g)$ and $N_2(g)$ at generation $g$ in the past and exchange migrants with the backwards-in-time one-generation matrix

$$M(g) = \begin{pmatrix} 1 - m_{12}(g) & m_{12}(g) \\ m_{21}(g) & 1 - m_{21}(g) \end{pmatrix},$$

where $m_{12}(g)$ is the probability that a lineage currently in population $1$ had its parent in population $2$. For lineage $i$, sampled in population $k_i$, let $a_i(0) = e_{k_i}$ and let $a_i(g)$ be the row vector of probabilities that its ancestor at generation $g$ lies in each population (ignoring coalescence); then $a_i(g) = a_i(0)\prod_{h=1}^{g} M(h)$. Writing $\Lambda(g)$ for the diagonal matrix with entries $1/N_1(g)$ and $1/N_2(g)$, the source takes as the probability that two lineages $i, j$ coalesce between generations $g-1$ and $g$

$$c(g) \;=\; a_i(g)\, \Lambda(g)\, a_j(g)^{\mathsf T},$$

that is, the chance that both ancestors are in the same subpopulation weighted by the reciprocal of that subpopulation's size, and as the coalescence probability at generation $g$

$$\pi(g) \;=\; c(g) \prod_{h=1}^{g-1} \bigl( 1 - c(h) \bigr).$$

**These are approximations, not exact conditional probabilities.** $c(1)$ is exact, but for $g \ge 2$ the formula uses the unconditional location laws $a_i(g)$, $a_j(g)$ and treats the two ancestors' locations as independent, whereas the conditional probability of coalescing at generation $g$ given no earlier coalescence must use the joint location law of the two lineages *given* that they have not coalesced, and survival is informative about where they are (pairs that shared a small deme are more likely to have coalesced already). Counterexample: sample both lineages in population $1$, take $N_1(1) = N_1(2) = 1$, $N_2(1) = N_2(2) = 2$, $m_{12}(1) = \tfrac12$, $m_{21}(1) = 0$ and no migration at $g = 2$. Then $c(1) = \tfrac14\cdot 1 + \tfrac14\cdot\tfrac12 = \tfrac38$ is exact, and the formula gives $c(2) = \tfrac38$ again; but given no coalescence at $g = 1$ (probability $\tfrac58$) the lineages are both in population $2$ with probability $\tfrac15$ and in different populations with probability $\tfrac45$, so the exact conditional probability at $g = 2$ is $\tfrac15\cdot\tfrac12 = \tfrac1{10}$, and the exact $\pi(2) = \tfrac58\cdot\tfrac1{10} = \tfrac1{16}$ against the formula's $\tfrac58\cdot\tfrac38 = \tfrac{15}{64}$. The approximation is good when every $1/N_k(h)$ with $h < g$ is small: conditioning on survival then perturbs the joint location law only by a relative amount of order $\max_{h<g,k} 1/N_k(h)$ (this error estimate is derived on this page, not stated in the source). The source introduces (12)–(13) as holding "given a few reasonable assumptions" and does not discuss this conditioning; the page therefore labels them as approximations.

Substituting $\pi$ into the discrete form of the expected-sharing integral gives the source's approximation to the expected fraction of genome shared through segments in a length range under an arbitrary history of sizes and migration rates.

## Depends on

- [Expected IBD sharing from coalescence times and Erlang segment lengths](expected-ibd-sharing-from-coalescence-times-and-erlang-segment-lengths.md)
- [Probability of no coalescence in one Wright–Fisher generation](../../kingman-s-coalescent-and-watterson-s-estimator/no-coal-prob.md)
- [Finite-state Markov chain with a given transition matrix](../../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)

## Expansion

The formulation is general enough to encode population splits and admixture pulses: setting $m_{12}(g) = m_{21}(g) = 0$ for $g < G$ and merging the two populations at $g = G$ encodes a split $G$ generations ago, and a single generation with large $m$ encodes an admixture pulse. If the ancestral population is assumed to have constant size from some generation $G$ into the indefinite past, the tail of the product has a closed form and only the first $G$ terms need to be accumulated, whatever the size trajectory before $G$. Because haplotype sharing is informative mainly about the recent past, where coalescence probabilities per generation are small, the product is close to one over the informative range, and the method resolves splits and migration on the order of tens to hundreds of generations — a regime in which methods based on local-ancestry deconvolution lose power because the exchanging populations are too similar to be told apart marker by marker.

## Sources

- P. F. Palamara, I. Pe'er, "Inference of historical migration rates via haplotype sharing", *Bioinformatics* 29 (2013), i180–i188, <https://doi.org/10.1093/bioinformatics/btt239> (PMC3694674). Methods, "IBD distributions in the presence of migration" and "The general case", Equations (4)–(14), with the migration-matrix coalescence probability at Equations (11)–(13).
