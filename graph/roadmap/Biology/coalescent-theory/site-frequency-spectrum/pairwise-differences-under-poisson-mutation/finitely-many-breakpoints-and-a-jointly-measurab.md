# Finitely many breakpoints and a jointly measurable local-tree field

Consider the [marked whole-chromosome ancestral recombination graph](marked-whole-chromosome-arg-on-0-1-with-homogene.md) of $n$ samples on $[0, 1)$ with homogeneous recombination intensity $\rho\, dx$, run up to the time $T_{\mathrm{GMRCA}}$ of the grand most recent common ancestor. Let $K_s$ be the number of lineages at time $s$. Then:

1. The number of recombination events is finite, with expectation

$$\frac{\rho}{2}\, \mathbb{E} \int_0^{T_{\mathrm{GMRCA}}} K_s\, ds < \infty.$$

The finiteness comes from the occupation estimate $\mathbb{E} \int_0^{T_1} K_s\, ds < \infty$ for [the ancestral line count with recombination](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md), with $T_1$ its first hitting time of $1$, and not from $\mathbb{E}[T_{\mathrm{GMRCA}}] < \infty$ alone. Hence the set $B$ of breakpoints is finite almost surely.

2. For each $x \in [0, 1)$ let $G_x$ be the local genealogy of the $n$ samples at $x$, a ranked labelled tree with branch lengths. Then $(x, \omega) \mapsto G_x(\omega)$ is jointly measurable, and $G_x$ is constant on each cell $[b_i, b_{i+1})$ of the half-open partition of $[0, 1)$ by $B$.

## Depends on

- [Marked whole-chromosome ARG on [0,1) with homogeneous recombination: construction](marked-whole-chromosome-arg-on-0-1-with-homogene.md)
- [The ancestral line count with recombination is positive recurrent](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Ranked labelled history](../../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Nonnegative integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Construction of the marked graph and identification of its line count](marked-whole-chromosome-arg-on-0-1-with-homogene.md)
- [Recurrence, absorption and the two-line formulas](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md)
- [Mean time at a given lineage count before the grand common ancestor](recombination-level-occupation.md)
- [Integrability of the total branch length without recombination](../../kingman-s-coalescent-and-watterson-s-estimator/integrable-total-length.md)
- [Expected marked ring count at a stopping time](../../../../Probability/markov-chains/construction-of-markov-chains/expected-marked-jump-count-at-a-stopping-time.md)
- [Monotone convergence for nonnegative integrals](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Pointwise limits of measurable functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Coalescence time is a measurable function of the genealogy](measurable-pair-coal-time.md)

## Expansion

1. **Occupation up to one line.** Establish finite mean for $T_{\mathrm{GMRCA}}$ and separately for the integral of $K_s$. For $n\ge 2$ and $\rho>0$, the missing estimate is summability of the [mean occupation times](recombination-level-occupation.md) weighted by the level $k$, over **all** $k\ge 2$, including $k>n$. Treat the pure-death case $\rho=0$ and the initial state $n=1$ separately.
2. **Counting recombinations.** Justify the marked ring identity for the stopped, bounded-rate constructions and the passage to the full graph. Count every split, not just a change of local tree. Check the result for $n=2$ against the [two-line expectation](../../two-locus-coalescent/lineage-count-birth-death-chain-rho-0-positive-r.md).
3. **Local trees.** Give the measurable extraction of a ranked history and its real epoch lengths at a fixed locus from the marked event history. Prove constancy on each half-open cell, including the value at its left endpoint, and right continuity. Specify a version on exceptional histories and prove measurability for the product of the Borel σ-algebra on $[0,1)$ and the event σ-algebra. Include the case of the pair coalescence time $T_x$ for $n=2$.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (local trees).
- C. Wiuf and J. Hein, Recombination as a point process along sequences, *Theor. Popul. Biol.* 55 (1999), 248–259, <https://pubmed.ncbi.nlm.nih.gov/10366550/> (local trees along the sequence).
