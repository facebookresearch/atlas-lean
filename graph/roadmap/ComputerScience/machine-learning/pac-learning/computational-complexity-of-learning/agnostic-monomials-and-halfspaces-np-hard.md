# NP-hardness of agnostically learning monomials and halfspaces properly

Feldman, Gopalan, Khot and Ponnuswami proved that agnostic learning of monomials by monomials is NP-hard even when the best monomial is almost perfect and the learner only needs accuracy slightly above one half.

**Theorem (Feldman–Gopalan–Khot–Ponnuswami, 2009).** For every constant $\varepsilon$ with $0 < \varepsilon < 1/4$, the following promise problem is $\mathrm{NP}$-hard: given a multiset of labeled examples in $\{0,1\}^n \times \{0,1\}$, distinguish the case that some monomial (a conjunction of literals over $x_1, \ldots, x_n$) agrees with the labels on at least a $1 - \varepsilon$ fraction of the examples from the case that every monomial agrees with the labels on at most a $1/2 + \varepsilon$ fraction. (Since $1/2 + \varepsilon < 1 - \varepsilon$, the two cases are disjoint.) Consequently, unless $\mathrm{NP} = \mathrm{RP}$, there is no randomized polynomial-time algorithm that, given i.i.d. examples from any distribution on $\{0,1\}^n \times \{0,1\}$ for which some monomial has error at most $\varepsilon$, outputs with probability at least $3/4$ a monomial with error less than $1/2 - \varepsilon$.

## Expansion

The reduction is from Label Cover with small soundness. Each label-cover vertex is encoded by a block of Boolean coordinates, and the examples are produced by a dictatorship-test style distribution: a labeling that satisfies most constraints yields a monomial (a conjunction of the coordinates corresponding to the chosen labels) agreeing with a $1 - \varepsilon$ fraction of examples. For soundness, any monomial agreeing with a $1/2 + \varepsilon$ fraction must, by a Fourier-analytic or combinatorial decoding argument on the blocks, involve few literals per block that can be decoded to a labeling satisfying a noticeable fraction of constraints, contradicting Label Cover soundness. The learning consequence follows by running a learner on the uniform distribution over the multiset.

Key unstated prerequisites needed before this node is ready for formalization:

- Label Cover and its NP-hardness with small soundness (PCP theorem with parallel repetition).
- Encoding labels as blocks of Boolean coordinates and decoding monomials into labelings.

## Depends on

- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)

## Proof depends on

- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)
- [Learners and agnostic PAC learnability](../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Sources

- V. Feldman, P. Gopalan, S. Khot and A. K. Ponnuswami, "On agnostic learning of parities, monomials, and halfspaces", SIAM Journal on Computing 39(2) (2009), 606–645, [doi:10.1137/070684914](https://doi.org/10.1137/070684914) (hardness of agnostically learning monomials by monomials).
