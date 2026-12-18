# Donnelly and Kurtz's lookdown genealogical processes for Fleming-Viot models with selection and recombination

Fleming-Viot processes with mutation, selection and recombination on a general type space are the de Finetti measures of exchangeable lookdown particle systems, which carry the complete genealogy of the population.

Let $E$ be a compact metric type space, let $B$ generate a Feller mutation process on $E$, let $\sigma$ be a bounded selection function, and, for types made of loci, let recombination at rate $r$ give an offspring that combines the loci of two parents. The Fleming-Viot process with mutation, selection and recombination is the probability-measure-valued process solving the corresponding well-posed martingale problem. Donnelly and Kurtz consider countable particle systems $(X_1(t), X_2(t), \dots)$ in which each level evolves by mutation, lower levels are copied to higher ones at neutral lookdown events, and selective and recombination events act through levels looking down at type-dependent rates.

**Theorem (Donnelly and Kurtz, 1999, Theorems 4.4 and 7.1).** Assume the hypotheses of the source's Section 4.2 on the generators of the particle system, under which the martingale problems for the lookdown system and for the measure-valued process are well posed, and start from an exchangeable law of $(X_1(0), X_2(0), \dots)$. Then $(X_1(t), X_2(t), \dots)$ is exchangeable for each fixed $t \ge 0$, so by de Finetti's theorem, for each fixed $t$, almost surely the weak limit

$$
Z(t) = \lim_{n \to \infty}\frac1n\sum_{i=1}^{n}\delta_{X_i(t)}
$$

exists. The process $Z$ is a Fleming-Viot process with mutation, selection and recombination started from the de Finetti measure of the initial types. Separately (Theorem 7.1(c), equation (7.7)), for the finite-particle systems of size $n$ constructed in equation (7.1), which are distinct from the first $n$ levels of the infinite system, the mixed moments of their empirical measures at finitely many times converge as $n \to \infty$ to those of $Z$. The complete genealogy of the population at each time can be recovered from the lookdown events. Separately, for the model without recombination (Section 9.3, Theorem 9.7), if the mutation process satisfies the source's strong connectivity condition and stationary distributions exist for both the selected and the neutral model, these stationary distributions are mutually absolutely continuous; the source remarks (Remark 9.8) that adding recombination can destroy existence or absolute continuity.

## Depends on

- [de Finetti's theorem for exchangeable sequences in a standard Borel space](../../../../Probability/foundations/exchangeable-sequences/de-finetti-theorem-for-exchangeable-sequences-in.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Poisson random measure with σ-finite intensity](../../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Uniqueness for martingale problems by duality](../../../../Probability/markov-chains/martingale-problems/uniqueness-of-martingale-problems-by-duality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fleming-Viot processes with mutation, selection and recombination and their martingale problems.
2. Construction of the lookdown particle system with neutral, selective and recombination events, and exchangeability at fixed times.
3. Fixed-time exchangeability and de Finetti limits, identification of the directing process with the Fleming-Viot martingale problem under the Section 4.2 hypotheses, recovery of genealogies, and, without recombination, mutual absolute continuity of the selected and neutral stationary laws.

## Sources

- [Donnelly and Kurtz, *Genealogical processes for Fleming-Viot models with selection and recombination*, The Annals of Applied Probability (1999)](https://doi.org/10.1214/aoap/1029962866)
