# Candidate and visible local-tree changes along the chromosome

Consider the [marked whole-chromosome ancestral recombination graph](marked-whole-chromosome-arg-on-0-1-with-homogene.md) of $n$ samples on $[0, 1)$ with homogeneous recombination intensity $\rho\, dx$. For a position $x$, let $G_x$ be the local tree at $x$ and $L_x$ its total branch length.

A candidate event in a Borel set $A \subseteq [0, 1)$ is a recombination event of the graph whose breakpoint $b$ lies in $A$ and falls on a branch of the local tree $G_b$. Then

$$\mathbb{E}\,\#\{\text{candidate events in } A\} = \frac{\rho}{2} \int_A \mathbb{E}[L_x]\, dx.$$

A visible change is a breakpoint $b$ with $G_b \ne G_{b-}$. Pathwise, every visible change is a candidate event, so the number of visible changes is at most the number of candidates. For $n = 2$ and $\rho > 0$ the inequality of expectations is strict: with positive probability the two parts created by a recombination coalesce with each other before either meets the other sample lineage, and the local tree does not change.

The statement uses the intensity $\rho\, dx$ only. General recombination measures are a separate target: [the continuum ARG with a general recombination measure](../../two-locus-coalescent/continuum-arg-with-a-general-finite-recombinatio.md).

## Depends on

- [Marked whole-chromosome ARG on [0,1) with homogeneous recombination: construction](marked-whole-chromosome-arg-on-0-1-with-homogene.md)

## Proof depends on

- [Expected marked ring count at a stopping time](../../../../Probability/markov-chains/construction-of-markov-chains/expected-marked-jump-count-at-a-stopping-time.md)
- [Finitely many breakpoints and a jointly measurable local-tree field](finitely-many-breakpoints-and-a-jointly-measurab.md)
- [Monotone convergence of nonnegative integrals](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [The zero-integral criterion for nonnegative measurable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [The two-locus marginal law of the homogeneous continuum ARG](../../two-locus-coalescent/continuum-arg-homogeneous-rho-dx-finite-locus-ma.md)
- [Mean coalescence time at the first locus of two linked sequences](../../two-locus-coalescent/lintegral-coalescence-time-a.md)

## Expansion

1. The local criterion for a candidate: just before the cut at $b$, the splitting lineage's mark at $b$ is a nonempty proper subset of the sample.
2. The cumulative intensity of candidates in $A$ up to the grand most recent common ancestor: $\frac{\rho}{2}\int_A L_x\,dx$.
3. The inclusion of visible breakpoints among candidates and, for $n = 2$ and $\rho > 0$, the positive probability of an invisible first cut whose two parts coalesce at the next event.

## Example

A check: for $n = 2$ the expected number of candidates in $[0, 1)$ is $\rho\, \mathbb{E}[T] = \rho$, where $T$ is the pair coalescence time.

## Sources

- C. Wiuf and J. Hein, Recombination as a point process along sequences, *Theor. Popul. Biol.* 55 (1999), 248–259, <https://pubmed.ncbi.nlm.nih.gov/10366550/> (the spatial process).
