# Hudson's algorithm without recombination samples Kingman's coalescent

Let $n \ge 1$ be an integer. Work at constant population size, without recombination, in coalescent time units in which each unordered pair of lineages merges at rate $1$. Write $\mathrm{Exp}(r)$ for the exponential law of rate $r>0$. Use exact real arithmetic and ideal independent exponential and uniform variates, not a finite-precision or pseudorandom implementation.

Start with the ordered singleton lineages of $n$ labeled samples. When $k \ge 2$ lineages remain, draw $E_k \sim \mathrm{Exp}(1)$ and an independent uniform unordered pair of their current labels $0,\dots,k-1$, wait $T_k=E_k/\binom{k}{2}$, and merge that pair. Use independent draws at different steps. The merged lineage takes the smaller label and the other lineages keep their relative order. Independence refers to the pairs of current labels, not to the pairs of sample subsets they denote. Stop after $n-1$ mergers and retain the final one-block partition; no exponential variable of rate zero is drawn.

The output is the ranked labeled history $H$ of the successive label pairs, together with the durations $(T_k)_{k=2}^n$. This pair encodes the genealogy: sample times are zero, a merger's time is the sum of the preceding durations including its own, and each branch length is its parent's time minus its child's time. The joint law $\mathcal L$ of the output is the product measure

$$\mathcal L\bigl(H,(T_k)_{k=2}^n\bigr)=\rho_n\otimes\bigotimes_{k=2}^n\mathrm{Exp}\!\binom{k}{2},$$

where $\rho_n$ is the random-joining law on ranked labeled histories. This is the joint history-and-duration law of Kingman's $n$-coalescent, the continuous-time Markov chain on sample partitions started from singleton blocks with each pair of blocks merging at rate $1$. The simulator samples its genealogy exactly.

Every ranked labeled history has probability $\bigl(\prod_{k=2}^n\binom{k}{2}\bigr)^{-1}$; this is not a claim of uniformity over unranked tree shapes. For $n=2$ the time to the most recent common ancestor is $T_2\sim\mathrm{Exp}(1)$, of mean $1$. For $n=1$ both vectors are empty, the genealogy consists of its single sample and its height is zero. With the empty-sample convention $n=0$, the algorithm returns empty vectors and the absorbing empty partition; no most recent common ancestor is asserted.

The clock convention matters when comparing formulations: Kelleher, Etheridge and McVean give total common-ancestor rate $k(k-1)$. Without recombination, one time unit in their convention equals two in the rate-$\binom{k}{2}$ convention used here. Their deletion of completed ancestral material does not change the recorded genealogy; the retained final partition above is a terminal-state convention.

## Depends on

- [Rate matrix of Kingman's partition-valued coalescent](../partition-valued-kingman-coalescent/partition-rate.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Ranked labeled history](../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Random joining](../ranked-labeled-histories-of-coalescent-trees/random-joining.md)
- [Ancestral partitions along a history as sets of blocks](../ranked-labeled-histories-of-coalescent-trees/partitions-of.md)
- [Law of the Kingman genealogy with random-joining topology](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/kingman-genealogy-measure.md)
- [Time to the most recent common ancestor](tmrca.md)

## Proof depends on

- [Holding times and jump chain of Kingman's n-coalescent are independent](../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Every ranked history is equally likely under random joining](../ranked-labeled-histories-of-coalescent-trees/random-joining-singleton-eq-inv.md)
- [Number of pairs of lineages](../ranked-labeled-histories-of-coalescent-trees/card-lineage-pair.md)
- [The ancestral partitions determine the ranked labeled history](../ranked-labeled-histories-of-coalescent-trees/partitions-of-injective.md)
- [Jump chain of Kingman's coalescent](../partition-valued-kingman-coalescent/jump-matrix.md)
- [Path probability of the Kingman coalescent jump chain](../partition-valued-kingman-coalescent/path-prob.md)
- [Partition rate matrix is a rate matrix](../partition-valued-kingman-coalescent/is-rate-matrix-partition-rate.md)
- [Jump-and-holding-time construction of a minimal CTMC](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Competing exponential clocks](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [The memoryless property characterizes the exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Mean of an exponentially distributed random variable](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-eq-inv-of-exp-measure.md)

## Expansion

For $n\ge 1$, the map taking a ranked labeled history to its sequence of ancestral partitions sends $\rho_n$ to the law of the first $n$ states of Kingman's jump chain, from the singleton partition through the one-block partition.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, "Efficient coalescent simulation and genealogical analysis for large sample sizes", PLoS Computational Biology 12(5) (2016), e1004842, <https://doi.org/10.1371/journal.pcbi.1004842>, section "Hudson's algorithm with sparse trees" (common-ancestor events and recording the genealogy). The equality of laws follows from the canonical holding-time and jump-chain result as above.
