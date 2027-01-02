# Distribution of the pairwise coalescence time in the island model

For two lineages in the finite island model with $d \ge 2$ demes and scaled migration rate $M > 0$, the coalescence time $T$ is the absorption time of a chain with two transient states, same deme ($s$) and different demes ($\delta$), whose transient generator, from the island-model rates, is

$$S = \begin{pmatrix} -(1 + M) & M \\ M/(d - 1) & -M/(d - 1) \end{pmatrix}.$$

Hence, for a start in state $i$, $P_i(T > t) = e_i^{\top} e^{tS}\mathbf 1$, and since coalescence occurs only from the same-deme state, at rate $1$, the density of $T$ is $f_i(t) = P_i(X_t = s)$. The eigenvalues of $S$ are $-\alpha$ and $-\beta$, the roots of $x^2 + (1 + M + b)x + b = 0$ with $b = M/(d - 1)$; the discriminant is $(1 + M - b)^2 + 4Mb > 0$, so $\alpha \ne \beta$ are real and positive, and both the survival function and the density are combinations of $e^{-\alpha t}$ and $e^{-\beta t}$. Integrating the survival function, $E_i[T] = e_i^{\top}(-S)^{-1}\mathbf 1$, which gives $d$ and $d + (d - 1)/M$. This is a direct derivation; the inverse instantaneous coalescence rate of the island model is computed from this two-exponential law.

## Depends on

- [Pair states of the island model](pair-state.md)
- [Transition rates of the two-lineage structured coalescent](rate.md)
- [Exit rate of a structured-coalescent state](exit-rate.md)
- [Closed-form mean coalescence times in the island model](mean-coalescence-time.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [First hitting time of a set of states](../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)
- [Matrix exponential of a time-scaled matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Inverse instantaneous coalescence rate](../inverse-instantaneous-coalescence-rate/iicr.md)

## Proof depends on

- [Almost-sure non-explosion of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Transition probabilities of a finite chain started at a fixed state](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-eq.md)
- [Intertwining identity for matrix exponentials](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Exit rates from transient phases to the absorbing state](../../phylogenetics/tree-shape-and-balance/phase-type-diversification-models/phase-exit-rates.md)
- [Validity conditions for a phase-type representation](../../phylogenetics/tree-shape-and-balance/phase-type-diversification-models/is-valid-ph.md)
- [Survival function, density and mean of a valid phase-type law](../../phylogenetics/tree-shape-and-balance/phase-type-diversification-models/phase-type-branch-length-likelihood.md)
- [Eigenvalues as roots of the characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Layer-cake formula for a nonnegative real random variable](../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md)
- [Characterisation of the island-model means by the first-step equations](first-step-equations-iff.md)

## Expansion

1. The phase-type law of $T$ for both sampling schemes, with transient generator $S$ from the island-model rates and density $f_i(t) = P_i(X_t = s)$.
2. The eigenvalues $-\alpha$, $-\beta$ of $S$, the discriminant identity and the explicit weights of the two exponentials in each sampling scheme's survival function and density, the inputs to its inverse instantaneous coalescence rate.
3. The identity $E_i[T] = e_i^{\top}(-S)^{-1}\mathbf 1$ and its agreement with the closed-form mean for each sampling scheme.

## Sources

- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard and L. Chikhi, On the importance of being structured: instantaneous coalescence rates and human evolution—lessons for ancestral population size inference?, Heredity 116 (2016), 362–371, section Linking population structure and population size change (the $n$-island coalescence-time density in the same two-exponential form). <https://doi.org/10.1038/hdy.2015.104>
