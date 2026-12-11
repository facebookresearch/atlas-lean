# Pure mutation model

For real numbers $p_i, q_i$ and a real vector $\pi$ indexed by the
$2^\ell$ genotypes, one generation of the mutation model sends $\pi$ to $\pi T$, where $T$ is the
mutation matrix (`mutationMatrix`):

$$(\pi T)(y) = \sum_x \pi(x)\, T(x, y).$$

When $\pi$ is the genotype distribution of the population and $0 < p_i, q_i < 1$, $\pi T$ is the
distribution one generation later.

## Sources

- C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675, numbering as in arXiv:1803.01767v2, eq. (2.8), p. 7, where the mutation model is $\pi(n) = \pi(0) T^n$, so that $\pi(n) = \pi(n - 1) T$.
