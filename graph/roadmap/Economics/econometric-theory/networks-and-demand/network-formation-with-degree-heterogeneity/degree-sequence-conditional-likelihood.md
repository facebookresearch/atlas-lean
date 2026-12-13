# The degree sequence is sufficient for degree heterogeneity, and tetrad swaps are free of it

In the [dyadic link formation model](dyadic-link-formation-model.md):

**Theorem.**

1. The likelihood has the exponential-family form

    $$
    \Pr(D = d \mid X, A_0) = c(X; \beta_0, A_0)\, \exp\bigl(S_1(d, X)'\beta_0\bigr)\, \exp\bigl(S_2(d)'A_0\bigr), \qquad S_1(d, X) = \sum_{i=1}^N \sum_{j<i} d_{ij} W_{ij}, \quad S_2(d) = (d_{1+}, \dots, d_{N+})',
    $$

    so, for fixed $X$ and $\beta_0$, the degree sequence is a [sufficient statistic](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf.md) for the family of laws of $D$ indexed by $A_0$.

2. With $\mathcal{D}_s$ the set of undirected binary adjacency matrices on the $N$ agents with the same degree sequence as $d$,

    $$
    \Pr\bigl(D = d \mid X, A_0, S_2(D) = S_2(d)\bigr) = \frac{\exp\bigl(\sum_{i=1}^N \sum_{j<i} d_{ij} W_{ij}'\beta_0\bigr)}{\sum_{v \in \mathcal{D}_s} \exp\bigl(\sum_{i=1}^N \sum_{j<i} v_{ij} W_{ij}'\beta_0\bigr)},
    $$

    which does not depend on $A_0$.

3. For four distinct agents $i, j, k, l$ let

    $$
    S_{ij,kl} = D_{ij} D_{kl} (1 - D_{ik})(1 - D_{jl}) - (1 - D_{ij})(1 - D_{kl}) D_{ik} D_{jl}
    $$

    and $\tilde W_{ij,kl} = W_{ij} + W_{kl} - (W_{ik} + W_{jl})$. Then

    $$
    \Pr\bigl(S_{ij,kl} = 1 \mid X, A_0, S_{ij,kl} \in \{-1, 1\}\bigr) = \frac{\exp(\tilde W_{ij,kl}'\beta_0)}{1 + \exp(\tilde W_{ij,kl}'\beta_0)},
    $$

    which does not depend on $A_{i0}, A_{j0}, A_{k0}, A_{l0}$.

The two tetrad configurations in part 3 have the same degree sequence, so swapping one for the other leaves the heterogeneity contribution unchanged; the conditional log-likelihood of these swaps, symmetrized over index permutations and summed over all tetrads, is the tetrad logit criterion.

## Depends on

- [Dyadic link formation with degree heterogeneity](dyadic-link-formation-model.md)
- [Sufficient statistic for a discrete family](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf.md)

## Proof depends on

- [Discrete factorization, sufficiency](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf-of-factorization.md): the exponential-family form is a factorization $g_{A_0}(S_2(d))\, h(d)$ with $h(d) = \exp(S_1(d, X)'\beta_0)$ free of $A_0$.

The rest is algebra on the product of logistic link probabilities: collecting the terms in each $A_{i0}$ gives the exponential-family form; conditioning on the degree sequence cancels $c(X; \beta_0, A_0)$ and $\exp(S_2(d)'A_0)$; and the tetrad identity follows by the same cancellation for the two wirings, which share a degree sequence and differ only in the four listed links.

## Sources

- B. S. Graham, "An econometric model of network formation with degree heterogeneity", *Econometrica* 85(4):1033–1063, 2017, <https://doi.org/10.3982/ECTA12679>: Section 2 (tetrad logit estimation), equations (2)–(5) with the surrounding derivations.
