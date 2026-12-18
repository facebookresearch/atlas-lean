# Gillespie–Orr extreme-value theory of mutational landscapes

This node covers the extreme-value theory of adaptive walks in strong-selection, weak-mutation (SSWM) mutational landscapes due to J. H. Gillespie (1983, 1984) and H. A. Orr (2002, 2003). Model a wild-type genotype and its $L$ single-step mutational neighbors as i.i.d. draws $W_0, W_1, \dots, W_L$ from a continuous fitness distribution $F$ lying in the Gumbel domain of attraction of extreme-value theory, with scale constants $c_L > 0$ and centering constants $d_L$ such that $F(c_L x + d_L)^{L+1} \to \exp(-e^{-x})$ for every $x$, with the wild-type having high fitness rank $i \ll L$ (meaning exactly $i - 1$ beneficial one-step mutants exist). Then in the $L \to \infty$ limit:

1. The fitness spacings $\Delta_k = W_{(k)} - W_{(k+1)}$ between adjacent ranked fitnesses ($W_{(1)}$ the largest) are asymptotically independent exponential random variables with $\mathbb{E}[\Delta_k] \approx c_L / k$: for each fixed $r$, $(\Delta_1/c_L, \dots, \Delta_r/c_L)$ converges in distribution to independent exponential variables with means $1, 1/2, \dots, 1/r$ (Gillespie, 1984).
2. Under SSWM fixation probabilities proportional to selection coefficients $s_k = W_{(k)} - W_{(i)}$, the transition probability from rank $i$ to rank $j < i$ is independent of the underlying fitness distribution $F$, and the mean fitness increment decreases geometrically along an adaptive walk (Orr, 2002, 2003).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the SSWM mutational landscape model and Gumbel-domain extreme-value convergence of top order statistics.
2. Proof of the exponential spacing theorem (Rényi representation in the extreme tail) for beneficial mutational effects $\Delta_k$.
3. Orr's theorem on the distribution of fitness effects among fixed beneficial mutations (Gamma/beta-like shift from exponential available effects) and universal rank-transition probabilities $P(i \to j)$.

## Sources

- J. H. Gillespie, "A simple stochastic gene substitution model", *Theoretical Population Biology* 23 (1983), 202–215 (strong selection and weak mutation among $n$ alleles with randomly assigned fitnesses: the mean number of substitutions from the $k$th fittest allele to the fittest does not depend on the model's parameters).
- J. H. Gillespie, "Molecular evolution over the mutational landscape", *Evolution* 38 (1984), 1116–1129.
- H. A. Orr, "The population genetics of adaptation: the adaptation of DNA sequences", *Evolution* 56 (2002), 1317–1330.
- H. A. Orr, "The distribution of fitness effects among beneficial mutations", *Genetics* 163 (2003), 1519–1526.
