# Fixation probability shape under dominance by A

This page describes the graph of the fixation probability $i \mapsto \pi_i$ of type $A$ in the two-strategy Moran game when $A$ dominates $B$ in both invasion and replacement. It says where the graph lies relative to the neutral line and how its discrete derivative varies.

**Model.** A population of $N$ individuals of types $A$ and $B$ plays a game with positive pay-off matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$, whose entry in row $k$ and column $\ell$ is the pay-off to an individual of type $k$ meeting one of type $\ell$ (type $A$ is $1$, type $B$ is $2$). With $i$ individuals of type $A$ and intensity of selection $w \in [0,1]$ (independent of $N$), fitnesses are

$$
f_i = 1 - w + w\Big[a\tfrac{i-1}{N-1} + b\tfrac{N-i}{N-1}\Big], \qquad g_i = 1 - w + w\Big[c\tfrac{i}{N-1} + d\tfrac{N-i-1}{N-1}\Big].
$$

In the Moran process one individual reproduces with probability proportional to fitness and one dies uniformly at random, so $i \to i+1$ with probability $\alpha_i = \frac{i f_i}{i f_i + (N-i) g_i}\frac{N-i}{N}$ and $i \to i-1$ with probability $\beta_i = \frac{(N-i) g_i}{i f_i + (N-i) g_i}\frac{i}{N}$. Let $\pi_i$ be the probability that $A$ fixes from $i$ individuals, $i \in \{0, \dots, N\}$ (so $\pi_0 = 0$ and $\pi_N = 1$), let $d_i = \pi_i - \pi_{i-1}$ for $i \in \{1, \dots, N\}$ be its discrete derivative and $r_i = f_i/g_i$; then $d_{i+1} = r_i^{-1} d_i$. Write $\rho_A = \pi_1$ and $\rho_B = 1 - \pi_{N-1}$ for the fixation probabilities of single mutants; the neutral value is $1/N$, and the neutral line is $\pi_i = i/N$.

**Evolutionary scenario.** Following Taylor et al., the top arrows record *invasion*: the first top arrow is $\rightarrow$ iff $r_1 > 1$ and the second is $\leftarrow$ iff $r_{N-1} < 1$ (the reverse arrows the opposite inequalities). The bottom double arrows record *replacement*: the first is $\Rightarrow$ iff $\rho_A > 1/N$, the second is $\Rightarrow$ iff $\rho_B < 1/N$. So $B \overset{\rightarrow\rightarrow}{\Rightarrow\Rightarrow} A$ means $r_1 > 1$, $r_{N-1} > 1$, $\rho_A > 1/N$ and $\rho_B < 1/N$.

**Theorem.** For $i \in \{1, \dots, N-1\}$: in $B \overset{\rightarrow\rightarrow}{\Rightarrow\Rightarrow} A$, $\pi_i > i/N$ and $d_i$ is decreasing (concave graph).

## Depends on

- [Moran fixation probability](../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)

## Proof depends on

- [Moran fixation probability](../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)
- [Fixation probability shape under dominance by B](fixation-probability-shape-under-dominance-by-b.md)

## Expansion

Because $f_i$ and $g_i$ are affine in $i$, the ratio $r_i$ is monotone in $i$. In this dominance scenario $r_i$ stays above $1$, so $d_{i+1}/d_i = r_i^{-1}$ stays below $1$ and $\pi$ is concave; comparing with the chord $i/N$ gives $\pi_i - i/N > 0$.

## Sources

- E. P. Souza, E. M. Ferreira, A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018): Section 3, Proposition 2. <https://doi.org/10.48550/arXiv.1805.00117> Published version: Journal of Mathematical Biology 78 (2019) 1033–1065, <https://doi.org/10.1007/s00285-018-1300-4>.
