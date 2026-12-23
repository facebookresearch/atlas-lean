# Convergence of Cannings ancestral partition chains for a fixed sample size

Fix $n \ge 2$ and assume the pattern-limit hypothesis of [the generator convergence lemma](generator-convergence-of-cannings-partition-chai.md), with limiting rate matrix $Q_n$ on the partitions of $[n]$. Then the one-generation transition matrices $\Pi_N$ of the ancestral partition chain satisfy

$$\Pi_N^{\lfloor t / c_N \rfloor} \to e^{t Q_n} \qquad \text{for every } t \ge 0,$$

and the finite-dimensional distributions of the chain run at time scale $1/c_N$ from the partition into singletons converge to those of the continuous-time Markov chain with rate matrix $Q_n$. The statement is for a fixed sample size and finite-dimensional distributions only; it makes no claim in path space.

The raw-moment hypothesis of Möhle and Sagitov, together with the transform from its limits to merger rates, is the hypothesis of [the classification programme](mohle-sagitov-classification-limiting-merger-rat.md).

## Depends on

- [Cannings model](../cannings-models/cannings-model.md)
- [Pair coalescence probability $c_N$](../cannings-models/coal-prob.md)
- [Sample partitions and the partition into singletons](../../partition-valued-kingman-coalescent/sample-partition.md)
- [One-generation ancestral transition matrix $\Pi_N$](../kingman-limit-of-cannings-models/ancestral-matrix.md)
- [Generator convergence of Cannings ancestral partition chains under pattern limits](generator-convergence-of-cannings-partition-chai.md)
- [Finite-dimensional distributions of a finite Markov chain](../kingman-limit-of-cannings-models/chain-fdd.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Law of the driving step sequence](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [Rounding down on the coalescent time scale](../kingman-limit-of-cannings-models/tendsto-floor-div-mul.md)
- [Compound-interest limit for the exponential in a Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md)
- [The rows of the ancestral matrix sum to one](../kingman-limit-of-cannings-models/sum-ancestral-matrix.md)
- [Joint probabilities at consecutive generations of a Markov chain](../../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Finite-dimensional distributions of a finite continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)

## Special cases

- $\Lambda$-coalescents: [Möhle–Sagitov limit of the lineage count](tendsto-lineage-matrix-pow.md).
- Kingman's coalescent: [transition matrices](../kingman-limit-of-cannings-models/tendsto-ancestral-matrix-pow.md) and [finite-dimensional distributions](../kingman-limit-of-cannings-models/tendsto-chain-fdd.md).
- [Sweepstake model](../cannings-models/exact-one-generation-sampling-identity-for-canni.md): [merger rates](../site-frequency-spectrum-under-coalescents/merger-rate-dirac-one.md) and [total rate](../site-frequency-spectrum-under-coalescents/total-merger-rate-dirac-one.md) for $\Lambda = \delta_1$.

## Sources

- M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761> (classification).
