# Waiting time for the coalescence of two lineages in a Cannings model

Consider a [Cannings model](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md) of population size $N\ge2$ with [pair-coalescence probability](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md) $c_N$, and use independent copies of its parent map in successive generations. For two distinct children let $T\in\{1,2,\dots\}\cup\{\infty\}$ be the first generation backwards in which their [ancestors](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestor.md) coincide.

1. For every integer $k\ge0$, $\Pr(T>k)=(1-c_N)^k$. For $k=0$ this is $1$, also when $c_N=1$.
2. If $c_N>0$, then $T$ is finite with probability one, and its mean is $1/c_N$, the [coalescent effective size](../../haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/coal-effective-size.md) $N_e$. If $c_N=0$, then $T=\infty$ with probability one.
3. For a sequence of Cannings models of sizes $N\to\infty$ with $c_N>0$ and $c_N\to0$, the law of $c_NT$ converges to the exponential law with rate $1$: $\Pr(c_NT>t)\to e^{-t}$ for every $t\ge0$.

The statement concerns two lineages. [Two models with the same $c_N$](equal-pair-clocks-and-different-three-lineage-laws.md) can have different genealogies for three lineages.

## Depends on

- [Cannings model of a haploid population](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Pair-coalescence probability of a Cannings model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [Ancestor](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestor.md)
- [Coalescent effective size of a Cannings model](../../haldane-s-survival-probability-of-a-beneficial-m/serial-transfer-model-of-the-lenski-experiment/coal-effective-size.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [The probability that two distinct children share a parent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md)
- [Weighted geometric series for the mean recurrence time sums to 1/p](../../../../EarthScience/hydrology-and-surface-processes/part-01/flood-frequency-and-return-period/weighted-geometric-tsum-eq-inv.md), for the mean
- [Two-sided bound for $\log(1 - x)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md), for item 3

## Expansion

- Source check: look for the statement for general exchangeable models in a textbook on coalescent theory, and cite it with an exact locator.

## Sources

- P. Sjödin, I. Kaj, S. Krone, M. Lascoux and M. Nordborg, [*On the Meaning and Existence of an Effective Population Size*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1449138/), Genetics 169(2) (2005), 1061–1070, "The coalescent", for the reading of an effective size as a time scale, as background.
- The statement in this form is derived here.
