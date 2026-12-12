# Verdu and Rosenberg's moments of admixture fractions under a general mechanistic model of hybrid populations

In a two-source model of a hybrid population, the mean admixture fraction obeys a linear recursion and its variance an explicit one; after a single pulse the variance halves each generation, and with constant positive contributions from both sources it tends to a positive limit.

Index generations so that generation $0$ consists of the founders, each taken from source $1$ with probability $s$ and from source $2$ otherwise. In each generation $g \ge 1$, each parent of a hybrid individual is independently from source $1$ with probability $s_{1,g}$, from source $2$ with probability $s_{2,g}$ and from the hybrid population of generation $g-1$ with probability $h_g = 1 - s_{1,g} - s_{2,g}$, under random mating in an infinite population. Let $H_g$ be the source-$1$ admixture fraction of a random individual of generation $g$, so $H_0 \in \{0,1\}$ and $H_g$ is the average of its two parents' fractions.

**Theorem (Verdu and Rosenberg, 2011).** For $g \ge 1$, $\mathbb E[H_g] = s_{1,g} + h_g\mathbb E[H_{g-1}]$ and

$$
\operatorname{Var}(H_g) = \frac12\Bigl(s_{1,g} + h_g\bigl(\operatorname{Var}(H_{g-1}) + \mathbb E[H_{g-1}]^2\bigr) - \mathbb E[H_g]^2\Bigr).
$$

For a single founding pulse ($s_{1,g} = s_{2,g} = 0$ for $g \ge 1$) this gives $\mathbb E[H_g] = s$ and $\operatorname{Var}(H_g) = s(1-s)/2^g$. If $s_{1,g} = s_1 \gt 0$ and $s_{2,g} = s_2 \gt 0$ are constant, then $\mathbb E[H_g] \to s_1/(s_1+s_2)$ and $\operatorname{Var}(H_g) \to s_1s_2/((s_1+s_2)(1+s_1+s_2)) \gt 0$. Continual admixture from only one source does not keep the variance positive: with $s_2 = 0 \lt s_1$ the mean tends to $1$ and the variance to $0$. Hence processes with equal mean admixture can be distinguished by the variance.

## Depends on

- [Variance of a single-chromosome ancestry fraction](../../admixture-linkage-disequilibrium/variance-of-genome-wide-ancestry-fraction-in-the.md)
- [LD moments immediately after admixture of populations already in LD](../../admixture-linkage-disequilibrium/ld-moments-immediately-after-admixture-of-linked-sources.md)

## Proof depends on

- [Total variance splits into true-score and error variance](../../../../Probability/statistical-estimation/item-response-models/reliability-and-generalizability/variance-eq-variance-cond-exp-add-varian.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The mechanistic model with time-varying contributions and the representation of $H_g$ as the average of two independent parental fractions.
2. Recursions for the first two moments by conditioning on the parents' origins, and their closed forms for a single pulse.
3. Fixed points of the recursions for constant contributions, with the positive limiting variance when both sources contribute and the degenerate one-source case.

## Sources

- [Verdu and Rosenberg, *A General Mechanistic Model for Admixture Histories of Hybrid Populations*, Genetics (2011)](https://doi.org/10.1534/genetics.111.132787)
