# First jump of the two-locus ancestral counts

In the [ancestral-material process](../coalescent-with-recombination-ancestral-material.md) at loci $A$ and $B$, let each pair of lineages merge at rate $1$ and each lineage carrying both loci split at rate $\rho/2$, where $\rho \ge 0$. Start with $a$ lineages carrying only $A$, $b$ carrying only $B$ and $c$ carrying both. Suppose $n_A = a+c \ge 2$ and $n_B = b+c \ge 2$.

Let $J$ be the waiting time to the first event and $X$ the triple of counts just after that event, **before** removing material at any newly resolved locus. Write $N_A,N_B$ for the numbers of lineages carrying each locus at that same point. With $k = a+b+c$, the time $J$ is exponential of rate

$$\lambda = \binom{k}{2} + \frac{c\rho}{2}.$$

The triple $X$ is independent of $J$. Its possible values and the corresponding marginal counts are given below. A row of weight $w$ has probability $w/\lambda$; omit rows of weight zero.

$$\begin{array}{c|cc|c}
X & N_A & N_B & w \\
\hline
(a-1,b,c) & n_A-1 & n_B & \binom{a}{2}+ac \\
(a,b-1,c) & n_A & n_B-1 & \binom{b}{2}+bc \\
(a,b,c-1) & n_A-1 & n_B-1 & \binom{c}{2} \\
(a-1,b-1,c+1) & n_A & n_B & ab \\
(a+1,b+1,c-1) & n_A & n_B & c\rho/2
\end{array}$$

## Depends on

- [Coalescent with recombination: ancestral-material state space and generator](../coalescent-with-recombination-ancestral-material.md)

## Proof depends on

- [Competing exponential clocks](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)

## Sources

- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer, 2008, §3.1.2, pp. 87–88 (jump rate before Theorem 3.2, independence and transition table in its proof), and §3.4.1, pp. 106–107 (waiting time and event choice).
