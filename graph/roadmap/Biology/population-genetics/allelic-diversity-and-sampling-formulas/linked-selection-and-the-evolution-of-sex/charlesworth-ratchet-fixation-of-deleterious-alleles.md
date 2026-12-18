# Charlesworth–Charlesworth equality of the substitution rate and the rate of increase of the least load under Muller's ratchet

In a non-recombining haploid population under Muller's ratchet with infinitely many sites, the number of fixed deleterious mutations stays within an almost surely squared-logarithmic distance of the least load, so the long-run substitution rate equals the long-run rate of increase of the least load.

Let a haploid population of constant size $N \ge 1$ follow the finite ratchet model: each of $N$ offspring picks its parent independently with probability proportional to $(1-s)^k$ ($0 \le s < 1$, $k$ the parent's load) and then gains an independent Poisson($U$) number of new mutations, each at a new site, with no recombination or back mutation. Let $k_{\min}(t)$ be the least load at time $t$ (its increases include jumps larger than one), $F_t$ the number of mutations carried by every individual at time $t$, and $T_t$ the age of the most recent common ancestor of the population at time $t$.

**Theorem (Charlesworth and Charlesworth, 1997).** Under the hypotheses above, in every generation all offspring choose the same parent with conditional probability at least $N^{-N}$, so $\mathbb{P}(T_t > j) \le (1 - N^{-N})^j$ for all $0 \le j \le t$, and by the Borel–Cantelli lemma $T_t = O(\log t)$ almost surely; since $F_t$ is at least the load of the common ancestor and at most $k_{\min}(t)$, almost surely

$$
0 \le k_{\min}(t) - F_t = O\big((\log t)^2\big), \qquad \text{hence} \quad \lim_{t \to \infty}\frac{F_t}{t} = \lim_{t \to \infty}\frac{k_{\min}(t)}{t}
$$

whenever either limit exists. The bound uses that the largest Poisson increment among $N$ offspring in a generation is eventually $O(\log t)$, also by Borel–Cantelli. The rate on the right counts the increase of the least load, not the number of click events; Charlesworth and Charlesworth's analytic click-rate approximations and their diploid results are not part of this statement.

## Depends on

- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Proof depends on

- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Finite ratchet model with infinitely many sites, least load and fixed mutations.
2. Geometric tail of the common-ancestor age and almost-sure logarithmic bounds by Borel–Cantelli.
3. Sandwich bound and equality of the long-run rates in units of load increase.

## Sources

- [B. Charlesworth and D. Charlesworth, *Rapid fixation of deleterious alleles can be caused by Muller's ratchet*, Genet. Res. 70 (1997), 63–73](https://doi.org/10.1017/s0016672397002899)
