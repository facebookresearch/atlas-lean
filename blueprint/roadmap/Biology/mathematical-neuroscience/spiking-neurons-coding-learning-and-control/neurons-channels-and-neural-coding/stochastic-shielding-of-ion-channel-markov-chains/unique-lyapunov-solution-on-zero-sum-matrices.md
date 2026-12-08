# Unique Lyapunov solution on zero-sum matrices

This page concerns the Lyapunov equation $LC + CL^{\top} = F$ for a matrix $L$ shaped like a transposed Markov generator. The equation is posed on symmetric matrices whose columns sum to zero, and the page asks when it has exactly one solution in that space.

Let $L$ be a real $n \times n$ matrix, for example the transposed generator $L = Q^{\top}$ of a Markov chain on $n$ states. Its kernel $\ker L$ is the set of vectors $v \in \mathbb{R}^n$ with $Lv = 0$. A null vector of $L$ is a nonzero element of $\ker L$, and it is nonnegative when $v_i \geq 0$ for $i = 1, \dots, n$. $L$ has zero column sums when $\sum_{i=1}^n L_{ij} = 0$ for every $j$, and nonnegative off-diagonal entries when $L_{ij} \geq 0$ for $i \neq j$.

Let $\mathcal{Y}$ be the set of real symmetric $n \times n$ matrices whose columns sum to zero.

**Lemma.** If $L$ has nonnegative off-diagonal entries, zero column sums, $\dim\ker L = 1$, and a nonnegative null vector, then for every $F \in \mathcal{Y}$ the Lyapunov equation $LC + CL^{\top} = F$ has a unique solution $C \in \mathcal{Y}$.

## Expansion

The map $\mathcal{A}(C) = LC + CL^{\top}$ sends $\mathcal{Y}$ into $\mathcal{Y}$ because $\sum_i (LC + CL^{\top})_{ij} = \sum_k C_{kj}\sum_i L_{ik} + \sum_k L_{jk}\sum_i C_{ik} = 0$. All nonzero eigenvalues of $L$ have negative real part, and the only null direction is the stationary vector, whose left counterpart (the all-ones vector) annihilates every column of $F$. The Fredholm alternative then gives existence and uniqueness on $\mathcal{Y}$.

## Sources

- D. R. Schmidt, R. F. Galán, P. J. Thomas, "Stochastic shielding and edge importance for Markov chains with timescale separation", *PLoS Computational Biology* 14(6) (2018) e1006206. Results, "Edge importance and decomposition of the stationary observed variance": Lemma 1 (Eq. 27); restated and proved in Methods, "Proof of Lemma 1". <https://doi.org/10.1371/journal.pcbi.1006206>. PMCID: PMC6023243.
