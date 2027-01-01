# Allele loss and extinction in a neutral clonal Galton–Watson population

Let $N,k$ be integers with $0<k<N$. Start a [neutral clonal population](neutral-clonal-type-counts.md)
with $k$ haploid founders of type $A$ and $N-k$ of type $a$. Every individual
independently produces offspring with the same law $\nu$ on $\mathbb N$,
irrespective of type. Each child inherits its parent's type. There is no
mutation, mating or selection.

Let $q$ be the [extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
of one founder's line. Write $Z_n^A$ and $Z_n^a$ for the counts of the two
types in generation $n$, starting at $n=0$. The time of loss of $A$ and the
population extinction time are

$$\tau_A=\inf\{n:Z_n^A=0\},\qquad
\tau_E=\inf\{n:Z_n^A+Z_n^a=0\},$$

with $\inf\varnothing=\infty$. On every path $\tau_A\le\tau_E$, and

$$\mathbb P(\tau_A<\infty)=q^k,\qquad
\mathbb P(\tau_E<\infty)=q^N,\qquad
\mathbb P(\tau_A<\infty,\ \tau_E=\infty)=q^k-q^N.$$

Allele loss is strictly more probable than population extinction exactly
when $0<q<1$. Both probabilities are zero when $q=0$ and one when $q=1$.
For $\nu\ne\delta_1$, a mean offspring number at most one implies $q=1$.
For the point mass $\delta_1$ at one child, $q=0$. These statements make
no comparison of finite expected loss times.

## Depends on

- [Neutral clonal type counts and loss times](neutral-clonal-type-counts.md)
- [Galton–Watson extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
- [Mean offspring number](../../../Probability/branching-processes/galton-watson-process/mean.md)

## Proof depends on

- [Loss probability for a fixed set of clonal founder types](loss-probability-for-a-fixed-set-of-clonal-founder-types.md): apply the extinction event identity and its probability formula to $\{A\}$ and $\{A,a\}$.
- [Removing a subset of finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md)
- [Galton–Watson extinction criterion](../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)
- [Extinction probability as the least fixed point](../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob.md)

## Expansion

Distinguish the pathwise comparison of the two times from the probability
of allele loss with population survival and the cases of equality in risk.

## Sources

- R. Lande, "Genetics and demography in biological conservation", Science 241 (1988), 1455--1460, <https://doi.org/10.1126/science.3420403>, abstract (distinct demographic and genetic effects). The neutral clonal branching model and formulas are independently derived here; genetic feedback on demography and future adaptability remain separate models.
