# Hermisson–Redner–Wagner–Baake maximum principle for mutation–selection balance

For mutation–selection models on long sequences with permutation-invariant fitness, the equilibrium mean fitness is given by a maximum principle over the mutational class of the ancestral distribution, which can differ from the population distribution.

Let types be binary sequences of length $L$ with fitness $L\,r(x)$ depending on the fraction $x \in [0,1]$ of mutated sites relative to a reference, $r$ continuous, and let each site flip at rate $\mu > 0$ in the parallel mutation–selection model; let $\bar r_L$ be the equilibrium mean fitness.

**Theorem (Hermisson, Redner, Wagner and Baake, 2002).** Under the hypotheses above,

$$
\lim_{L \to \infty}\frac{\bar r_L}{L} = \sup_{x \in [0,1]}\Big[r(x) - \mu\big(1 - 2\sqrt{x(1-x)}\big)\Big],
$$

and if the supremum is attained at a unique point $\hat x$, the ancestral distribution concentrates at $\hat x$, while the population mean $\bar x$ is related to $\hat x$ by the authors' explicit formula and can differ from it (for a constant landscape both equal $1/2$). If the maximisers are not unique the mean-fitness formula still holds but the ancestral distribution need not concentrate at a single point.

## Depends on

- [Mutation–selection balance in a haploid population](../../mutation-selection-balance/haploid-mutation-selection-balance.md)

## Proof depends on

- [Mutation–selection balance in a haploid population](../../mutation-selection-balance/haploid-mutation-selection-balance.md)
- [Varadhan's integral lemma](../../../../Probability/large-deviations/varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Parallel mutation–selection model with permutation-invariant fitness.
2. Large-$L$ maximum principle for the mean fitness.
3. Ancestral versus population distributions and the role of a unique maximiser.

## Sources

- [J. Hermisson, O. Redner, H. Wagner and E. Baake, *Mutation-selection balance: ancestry, load, and maximum principle*, Theor. Popul. Biol. 62 (2002), 9–46](https://doi.org/10.1006/tpbi.2002.1582)
