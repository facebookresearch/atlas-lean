# Baird-Barton-Etheridge distribution of surviving blocks of an ancestral genome

Along a single line of descent, an individual inherits on average $(K + L(g-1))/2^{g-1}$ blocks of an ancestor's genome from $g$ generations back, so the chance of inheriting any block tends to $0$.

Let a genome consist of $K$ chromosomes of total map length $L$ Morgans, and let crossovers in each meiosis form independent Poisson processes of rate $1$ per Morgan (no interference). For an individual and one of its ancestors $g \ge 1$ generations back along a single genealogical path, let $N_g$ be the number of distinct blocks of the ancestor's genome inherited by the individual along that path.

**Theorem (Baird, Barton and Etheridge, 2003).** The expected number of inherited blocks is

$$
\mathbb E[N_g] = \frac{K + L(g-1)}{2^{g-1}},
$$

and consequently, by Markov's inequality, the probability that the ancestor contributes any material along the path satisfies $P(N_g \ge 1) \le (K + L(g-1))/2^{g-1} \to 0$ as $g \to \infty$; the bound becomes small once $2^{g-1}$ is large compared with $K + Lg$, that is, a few generations beyond $\log_2 L$. This is an upper bound on the probability of contributing, not an asymptotic equality. The source further studies, in a large population with many paths, the distribution of the number and lengths of surviving blocks.

## Depends on

- [Genome-wide IBD sharing between distant relatives](../../../quantitative-genetics/gene-dropping-and-identity-by-descent/genome-wide-ibd-sharing-between-distant-relatives.md)
- [Count-sampled and position-sampled ancestry tract lengths](../../admixture-linkage-disequilibrium/tract-length-law-in-the-poisson-switch-model.md)

## Proof depends on

- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Crossover processes along a single line of descent and the alternation of inherited segments between the two parental copies.
2. Counting segments: after $g-1$ meioses the path carries on average $K + L(g-1)$ segment boundaries plus chromosome ends, of which an expected fraction $2^{-(g-1)}$ descends from the given ancestor.
3. Markov's inequality for the probability of contributing, and the extension to many paths in a large population.

## Sources

- [Baird, Barton and Etheridge, *The distribution of surviving blocks of an ancestral genome*, Theoretical Population Biology (2003)](https://doi.org/10.1016/S0040-5809(03)00098-4)
