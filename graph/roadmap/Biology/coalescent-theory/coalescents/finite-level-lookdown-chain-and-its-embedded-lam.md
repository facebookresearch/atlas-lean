# The first n lookdown levels have Kingman's coalescent as genealogy

Fix integers $0\le n\le N$ with $N\ge1$ and a deterministic observation time $T\ge0$. In the [finite shifting lookdown process](../../population-genetics/diffusion-theory/fleming-viot-processes/finite-level-lookdown-process-and-projective-con.md), each pair $i<j$ has an independent rate-one reproduction clock. Trace the neutral ancestry of the individuals at levels $1,\ldots,n$ at time $T$ backward over $[0,T]$. Mutations do not merge or relocate ancestral lines. Individuals with equal types are not thereby identified as ancestors. No exchangeability assumption on initial types is needed for this genealogical statement.

At a forward reproduction arrow $i\to j$, the map from post-event levels to their pre-event parents is

$$a_{ij}(\ell)=\begin{cases}\ell,&\ell<j,\\i,&\ell=j,\\\ell-1,&\ell>j.\end{cases}$$

Let $A_k^T(s)$ be the ancestral level of sampled individual $k$ at forward time $s\le T$. With Birkner's convention, $A_k^T(s)$ crosses the arrows in $(s,T]$, so it is right-continuous in $s$. The partition

$$k\sim_{R_n(v)}\ell\quad\Longleftrightarrow\quad A_k^T(T-v)=A_\ell^T(T-v),\qquad 0\le v\le T,$$

is consequently left-continuous in backward elapsed time $v$, as stated in Birkner's Remark 1.5.3. Its right-continuous version $\widehat R_n$ applies each merger at the corresponding backward event time. Equivalently, take the right limit for $v<T$ and the same terminal value at $T$. Since the observation time is deterministic and Poisson clocks have no atoms at deterministic times, these versions agree almost surely at every fixed deterministic $v$. They need not agree at the random merger times.

The process $\widehat R_n$, started from the singleton partition and restricted to $[0,T]$, is Kingman's $n$-coalescent, with the [partition rate matrix](../partition-valued-kingman-coalescent/partition-rate.md):

$$Q_n(\pi,\pi')=\begin{cases}1,&\pi'\text{ merges exactly two blocks of }\pi,\\-\binom{|\pi|}{2},&\pi'=\pi,\\0,&\text{otherwise}.\end{cases}$$

The empty sample and the one-block partition are absorbing. In particular the two-lineage merger time in the continued coalescent has law $\operatorname{Exp}(1)$; within the observed interval its survival probability at $0\le v\le T$ is $e^{-v}$. There are no simultaneous multiple mergers. The genealogy of the first $n$ levels is independent of the ambient size $N\ge n$, and restriction to a smaller sampled prefix gives that prefix's genealogy.

## Remarks

The source's claims beyond the statement above.

Etheridge (§2, p. 8, Definition 2.1 and Remark 2.2) uses a different rule: at rate $j-1$, level $j>1$ copies the type of a uniformly chosen lower level without shifting any levels. For $1\le n\le N$, the two paragraphs following Remark 2.2 identify the genealogy of the first $n$ levels in this model with Kingman's $n$-coalescent, independently of the population size.

## Depends on

- [Finite-level lookdown process: consistency, exchangeability and fixed-time sampling](../../population-genetics/diffusion-theory/fleming-viot-processes/finite-level-lookdown-process-and-projective-con.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Independence of the family of clocks](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Rate matrix of Kingman's partition-valued coalescent](../partition-valued-kingman-coalescent/partition-rate.md)
- [Path of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Exponential law](../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Independent Poisson counts on disjoint sets](../../../Probability/point-processes/poisson-point-processes/map-apply-pi.md)
- [Independent restrictions to disjoint sets of times and clock labels](../../../Probability/point-processes/poisson-point-processes/map-restrict-pi.md)
- [Mapping theorem for Poisson points: time reversal on a fixed interval](../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Uniformization of the transition function](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-eq-exp-smul-uniformized.md)
- [Strong lumpability of finite Markov chains](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)
- [Number of distinct two-block mergers](../partition-valued-kingman-coalescent/card-is-merge.md)
- [Validity of Kingman's partition rate matrix](../partition-valued-kingman-coalescent/is-rate-matrix-partition-rate.md)
- [Finite-dimensional distributions of the Markov chain path](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Distribution function of an exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)

## Sources

- M. Birkner, [*Stochastic population models*](https://www.staff.uni-mainz.de/birkner/SPM2526/StochPopModels_25-26.pdf), Johannes Gutenberg University Mainz, winter 2025/26, preliminary lecture notes dated 19 February 2026. §1.2, Definition 1.2.3, (1.16), p. 14, and Remark 1.2.8(1), p. 15, for Kingman's rates and holding times; §1.5, (1.27), p. 23, and Remark 1.5.2, (1.29), p. 24, for the insertion rule and clocks; Remark 1.5.3, (1.35) and the discussion of $R_N(v)$ on p. 26, for the ancestral levels and the left-continuous genealogy.
- A. Etheridge, [*Diffusion Process Models in Mathematical Genetics*](https://www.stats.ox.ac.uk/~etheridg/popgen/notes.pdf), University of Oxford, [Hilary term 2007](https://www.stats.ox.ac.uk/~etheridg/popgen/), §2, p. 8, Definition 2.1, Remark 2.2 and the next two paragraphs, for the non-shifting convention and its genealogy.

The main result in the right-continuous form above, including agreement at fixed times, the empty sample and restriction under common clocks, is derived here.
