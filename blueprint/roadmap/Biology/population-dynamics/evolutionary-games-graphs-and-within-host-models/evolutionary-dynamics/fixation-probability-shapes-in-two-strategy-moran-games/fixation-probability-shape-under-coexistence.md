# Fixation probability shape under coexistence

This page describes the graph of the fixation probability $i \mapsto \pi_i$ of type $A$ in the two-strategy Moran game when the invasion scenario is coexistence. It says where the discrete derivative turns from decreasing to increasing, and whether and where the graph crosses the neutral line.

**Model.** A population of $N$ individuals of types $A$ and $B$ plays a game with positive pay-off matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$, whose entry in row $k$ and column $\ell$ is the pay-off to an individual of type $k$ meeting one of type $\ell$ (type $A$ is $1$, type $B$ is $2$). With $i$ individuals of type $A$ and intensity of selection $w \in [0,1]$ (independent of $N$), fitnesses are

$$
f_i = 1 - w + w\Big[a\tfrac{i-1}{N-1} + b\tfrac{N-i}{N-1}\Big], \qquad g_i = 1 - w + w\Big[c\tfrac{i}{N-1} + d\tfrac{N-i-1}{N-1}\Big].
$$

In the Moran process one individual reproduces with probability proportional to fitness and one dies uniformly at random, so $i \to i+1$ with probability $\alpha_i = \frac{i f_i}{i f_i + (N-i) g_i}\frac{N-i}{N}$ and $i \to i-1$ with probability $\beta_i = \frac{(N-i) g_i}{i f_i + (N-i) g_i}\frac{i}{N}$. Let $\pi_i$ be the probability that $A$ fixes from $i$ individuals, $i \in \{0, \dots, N\}$ (so $\pi_0 = 0$ and $\pi_N = 1$), let $d_i = \pi_i - \pi_{i-1}$ for $i \in \{1, \dots, N\}$ be its discrete derivative and $r_i = f_i/g_i$; then $d_{i+1} = r_i^{-1} d_i$. Write $\rho_A = \pi_1$ and $\rho_B = 1 - \pi_{N-1}$ for the fixation probabilities of single mutants; the neutral value is $1/N$, and the neutral line is $\pi_i = i/N$.

**Evolutionary scenarios.** Following Taylor et al., the top arrows record *invasion*: the first top arrow is $\rightarrow$ iff $r_1 > 1$ and the second is $\leftarrow$ iff $r_{N-1} < 1$. The bottom double arrows record *replacement*: the first is $\Rightarrow$ iff $\rho_A > 1/N$, the second is $\Rightarrow$ iff $\rho_B < 1/N$. The top arrows alone form the *invasion scenario*. So the invasion scenario $B \overset{\rightarrow\leftarrow}{} A$ means $r_1 > 1$ and $r_{N-1} < 1$. Its evolutionary scenarios are $B \overset{\rightarrow\leftarrow}{\Rightarrow\Rightarrow} A$ ($\rho_A > 1/N$ and $\rho_B < 1/N$), $B \overset{\rightarrow\leftarrow}{\Leftarrow\Leftarrow} A$ ($\rho_A < 1/N$ and $\rho_B > 1/N$) and $B \overset{\rightarrow\leftarrow}{\Rightarrow\Leftarrow} A$ ($\rho_A > 1/N$ and $\rho_B > 1/N$).

**Inflection and crossing indices.** For an index $j \in \{1, \dots, N-1\}$, the discrete derivatives on the two sides of $j$ are $d_j = \pi_j - \pi_{j-1}$ and $d_{j+1} = \pi_{j+1} - \pi_j$. In particular, for the index $i^*$ in the theorem, $d_{i^*} = \pi_{i^*} - \pi_{i^*-1}$ and $d_{i^*+1} = \pi_{i^*+1} - \pi_{i^*}$. The index $i^*$, where $d_i$ turns from decreasing to increasing, is the *inflection point*; the graph is concave where $d_i$ decreases and convex where $d_i$ increases. The index $\bar i$ in the theorem is where the graph of $\pi$ crosses the neutral line.

**Theorem.** If the invasion scenario is $B \overset{\rightarrow\leftarrow}{} A$, there is a unique $i^* \in \{1,\dots,N-1\}$ with $d_{i+1} < d_i$ for $i < i^*$, $d_{i+1} > d_i$ for $i > i^*$ and $d_{i^*+1} \ge d_{i^*}$, the inflection point (concave then convex). In $B \overset{\rightarrow\leftarrow}{\Rightarrow\Leftarrow} A$ the graph crosses the neutral line exactly once: there is a unique $\bar i \in \{2, \dots, N-1\}$ with $\pi_i \ge i/N$ for $i < \bar i$ and $\pi_i < i/N$ for $i \ge \bar i$; in $B \overset{\rightarrow\leftarrow}{\Rightarrow\Rightarrow} A$ (resp. $\Leftarrow\Leftarrow$) $\pi_i > i/N$ (resp. $< i/N$) for all $i \in \{1, \dots, N-1\}$.

Without the last condition $i^*$ need not be unique: if $d_{i+1} < d_i$ for $i \le j$ and $d_{i+1} > d_i$ for $i > j$, both $j$ and $j+1$ satisfy the first two conditions. The source prints $\{2,\dots,N-2\}$ for the range of $\bar i$, but $\bar i=N-1$ occurs: for $N=3$, $w=1$ and $(a,b,c,d)=(23/4,33/4,10,1)$ one gets $\rho_A=21/55>1/3$, $\rho_B=4/11>1/3$ and $\pi_2=7/11<2/3$.

## Depends on

- [Moran fixation probability](../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)

## Proof depends on

- [Moran fixation probability](../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)

## Expansion

Because $f_i$ and $g_i$ are affine in $i$, the ratio $r_i$ is monotone in $i$. In the coexistence scenarios $r_i$ decreases and crosses $1$ once, so $d_{i+1}/d_i = r_i^{-1}$ crosses $1$ once, which produces the unique inflection point. A concave-then-convex sequence through $(0,0)$ and $(N,1)$ crosses the chord $i/N$ at most once, which gives the single-crossing statement.

## Sources

- E. P. Souza, E. M. Ferreira, A. G. M. Neves, "Fixation probabilities for the Moran process in evolutionary games with two strategies: graph shapes and large population asymptotics", arXiv:1805.00117 (2018): Section 3, Proposition 3. <https://doi.org/10.48550/arXiv.1805.00117> Published version: Journal of Mathematical Biology 78 (2019) 1033–1065, <https://doi.org/10.1007/s00285-018-1300-4>.
