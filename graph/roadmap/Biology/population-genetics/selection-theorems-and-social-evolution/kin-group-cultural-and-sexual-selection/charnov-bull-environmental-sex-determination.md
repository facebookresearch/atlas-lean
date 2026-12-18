# Charnov–Bull theorem on environmental sex determination

When the fitness return of being male versus female differs among the patches in which offspring develop, a rare environmental sex-determination strategy that develops as the relatively more profitable sex in each patch can invade a population with genotypic $1:1$ sex determination; Charnov and Bull gave this condition.

Let offspring develop in patch types $j$ with frequencies $c_j > 0$, an individual in patch $j$ having fitness $m_j > 0$ as a male and $f_j > 0$ as a female, without patch choice; let the resident population determine sex genotypically with probability $1/2$ in every patch, with total male and female fitness $\bar M = \frac12\sum_jc_jm_j$ and $\bar F = \frac12\sum_jc_jf_j$, and let a rare mutant develop as male exactly in patches with $m_j/\bar M > f_j/\bar F$.

**Theorem (Charnov and Bull, 1977).** Under the hypotheses above, the Shaw–Mohler invasion fitness of a strategy is proportional to its expected male fitness divided by $\bar M$ plus its expected female fitness divided by $\bar F$, so the mutant invades if and only if

$$
\sum_jc_j\max\Big(\frac{m_j}{\bar M}, \frac{f_j}{\bar F}\Big) > \sum_jc_j\,\frac12\Big(\frac{m_j}{\bar M} + \frac{f_j}{\bar F}\Big),
$$

which holds whenever $m_j/f_j$ is not constant across patches; if it is constant the two strategies are equivalent. This is an invasion result against the $1:1$ resident; that the threshold strategy is itself evolutionarily stable requires the further analysis of the source at the new resident.

## Depends on

- [Shaw–Mohler invasion fitness](../fisher-s-sex-ratio-principle/w.md)

## Proof depends on

- [Shaw–Mohler invasion fitness](../fisher-s-sex-ratio-principle/w.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Patch-dependent sex-specific fitness and the Shaw–Mohler fitness.
2. Invasion of the environmental strategy against genotypic $1:1$ sex determination.
3. Equality case and the separate question of evolutionary stability.

## Sources

- [E. L. Charnov and J. Bull, *When is sex environmentally determined?*, Nature 266 (1977), 828–830](https://doi.org/10.1038/266828a0)
