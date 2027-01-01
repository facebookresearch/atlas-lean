# Coalescent effective size and the variance of the offspring number

Consider a [Cannings model](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md) of population size $N\ge2$, with [pair-coalescence probability](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md) $c_N$. Let $\sigma^2$ be the variance of the [offspring number](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/offspring.md) of one parent; it is the same for all parents. Then an offspring number has mean $1$, and

$$
c_N=\frac{\sigma^2}{N-1}.
$$

1. $c_N=0$ if and only if, with probability one, every parent has exactly one child. In this case two lineages never coalesce, and there is no coalescent effective size.
2. If $c_N>0$, then the [coalescent effective size](../../haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/coal-effective-size.md) in haploid units is

    $$
    N_e=\frac1{c_N}=\frac{N-1}{\sigma^2}\ge1,
    $$

    with $N_e=1$ if and only if, with probability one, all children have the same parent.
3. $N_e=N$ if and only if $\sigma^2=1-1/N$, which is the value for the [Wright–Fisher model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/wright-fisher-as-a-cannings-model-satisfying-moh.md). A larger variance gives $N_e<N$, and a smaller positive variance gives $N_e>N$.
4. For every $N\ge2$ and every real number $x\ge1$ there is a Cannings model of size $N$ with $N_e=x$.

So $N_e$ is a scale for the coalescence of two lineages and not a census size.

## Depends on

- [Cannings model of a haploid population](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Offspring numbers of a parent map](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/offspring.md)
- [Pair-coalescence probability of a Cannings model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [Coalescent effective size of a Cannings model](../../haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/coal-effective-size.md)
- [Wright–Fisher as a Cannings model with clock N generations](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/wright-fisher-as-a-cannings-model-satisfying-moh.md)

## Proof depends on

- [The probability that two distinct children share a parent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md)
- [Every parent has the same offspring factorial moments](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/factorial-moment-eq.md)
- [The offspring numbers add up to the population size](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/sum-offspring.md)

## Expansion

- Source check: compare the formula with equation (1) of Wakeley, King, Low and Ramachandran.

## Sources

- J. Wakeley, L. King, B. S. Low and S. Ramachandran, Gene genealogies within a fixed pedigree, and the robustness of Kingman's coalescent, Genetics 190 (2012), 1433–1445, equation (1). <https://doi.org/10.1534/genetics.111.135574> (not read; unverified), for the pair-coalescence probability.
- M. Nordborg, Coalescent theory, in D. J. Balding, M. Bishop and C. Cannings (eds.), *Handbook of Statistical Genetics*, Wiley, Chichester, 2001, pp. 179–212 (general reference for effective population size) (not read; unverified).
- The four items are derived here.
