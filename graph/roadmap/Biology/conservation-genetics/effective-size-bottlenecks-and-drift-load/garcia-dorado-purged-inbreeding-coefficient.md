# Garcia-Dorado's purged inbreeding coefficient and predicted fitness decline of shrunk populations

In a population that shrinks to size $N$, inbreeding and purging act jointly through a purged inbreeding coefficient $g_t$, and expected fitness declines as $W_0e^{-\delta g_t}$.

Consider a large ancestral population carrying recessive deleterious alleles with inbreeding depression rate $\delta \gt 0$ (so that fitness declines as $e^{-\delta F}$ without selection), which shrinks to constant effective size $N$. Let $F_t$ be the standard inbreeding coefficient, with $F_0 = 0$, and let $d \ge 0$ be the purging coefficient determined by the homozygous effects of the deleterious alleles.

**Theorem (García-Dorado, 2012).** The purged inbreeding coefficient defined by $g_0 = 0$ and

$$
g_t = \Bigl[\Bigl(1 - \frac{1}{2N}\Bigr)g_{t-1} + \frac{1}{2N}\Bigr]\bigl(1 - 2dF_{t-1}\bigr)
$$

predicts expected fitness $\mathbb E[W_t] \approx W_0e^{-\delta g_t}$. For $d = 0$, $g_t = F_t$ and the classical inbreeding prediction is recovered; purging slows the fitness decline appreciably only when $Nd$ is large, and the source extends the prediction to include new mutation and standard selection.

## Depends on

- [Lethal equivalents and the inbreeding load](../../population-genetics/inbreeding-and-regular-systems-of-mating/lethal-equivalents-and-the-inbreeding-load.md)
- [Identity by descent under a Wright–Fisher genealogy](../../population-genetics/effective-population-size/identical-by-descent.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Model of recessive deleterious alleles, inbreeding depression rate $\delta$ and purging coefficient $d$.
2. Derivation of the recursion for the purged inbreeding coefficient $g_t$ from the reduction of the frequency of deleterious homozygotes by selection.
3. Predicted fitness trajectory and conditions for efficient purging.

## Sources

- [García-Dorado, *Understanding and Predicting the Fitness Decline of Shrunk Populations: Inbreeding, Purging, Mutation, and Standard Selection*, Genetics (2012)](https://doi.org/10.1534/genetics.111.135541)
