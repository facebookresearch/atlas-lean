# Unique regime transition of the ℓ-graphs ℓ_N^{2,2}

This page concerns the evolutionary regime of the ℓ-graphs $\ell_N^{2,2}$, built from a clique and two extra vertices, under the Birth–Death Moran process, for orders $N$ from 7 to 15, and how it changes as the mutant fitness grows.

**Moran process on a graph.** Let $G$ be a connected undirected graph on $V = \{1,\dots,N\}$, of order $N$, with degrees $d_i$ and $w_{ij} = 1/d_i$ for neighbours ($0$ otherwise). Mutants have fitness $r > 0$ and residents fitness $1$. The state is the set $S$ of mutant vertices, the total reproductive weight is $w_S(r) = r|S| + N - |S|$, and, for $j \notin S$ and $j \in S$ respectively,

$$P_{S,S\cup\{j\}}(r) = \frac{r\sum_{i\in S} w_{ij}}{w_S(r)},\qquad P_{S,S\setminus\{j\}}(r) = \frac{\sum_{i\notin S} w_{ij}}{w_S(r)}$$

(a reproducing individual is chosen proportionally to fitness and its offspring replaces a uniformly chosen neighbour). The state stays $S$ with the remaining probability $P_{S,S}(r)$, and $P_{S,S'}(r) = 0$ for every other $S'$. The fixation probabilities $\Phi_S(r)$ solve $\Phi_S = \sum_{S'}P_{S,S'}\Phi_{S'}$ with $\Phi_\emptyset = 0$, $\Phi_V = 1$, and $\Phi(r) = \frac1N\sum_i \Phi_{\{i\}}(r)$ is a rational function of $r$ with rational coefficients. For the well-mixed population

$$\Phi_0(r) = \frac{1 - r^{-1}}{1 - r^{-N}} = \frac{r^{N-1}}{r^{N-1} + \cdots + r + 1}.$$

For $r > 1$, $G$ is an amplifier at $r$ if $\Phi(r) > \Phi_0(r)$ and a suppressor if $\Phi(r) < \Phi_0(r)$; a transition is a fitness $r_c > 1$ where $\Phi - \Phi_0$ changes sign. A graph shows suppression up to a unique transition to amplification when it has exactly one transition $r_c$, is a suppressor for $1 < r < r_c$ and an amplifier for $r > r_c$.

**ℓ-graphs.** For integers $n, m \ge 1$ with $n + m \le N - 2$, the ℓ-graph $\ell_N^{n,m}$ is a clique $K_{N-2}$ (the complete graph on $N - 2$ vertices) together with two adjacent extra vertices, joined respectively to disjoint sets of $n$ and $m$ vertices of the clique.

**Theorem.** Under the Moran process above, exact computation of $\ell_N^{2,2}$ for $7 \le N \le 15$ shows suppression up to a unique transition to amplification.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying each linear equation by $w_S(r)$ clears denominators, so $\Phi(r)$ is the ratio of two integer polynomials; it is recovered exactly by solving the system at enough rational values of $r$ and interpolating, which turns the sign of $\Phi - \Phi_0$ into a polynomial root count on $(1,\infty)$. The suppression mechanism in $\ell$-graphs and clique-wheels combines a dense core, where a mutant is quickly replaced, with sparse peripheral links that funnel replacements into the core, balancing the star-like amplification of hubs.

## Sources

- F. Alcalde Cuesta, P. González Sequeiros, Á. Lozano Rojo, "Evolutionary regime transitions in structured populations", PLoS ONE 13(11):e0200670 (2018), Results, section 'Regime transitions for ℓ-graphs', Fig 6 and S2 Table, <https://doi.org/10.1371/journal.pone.0200670>, PMCID PMC6261048.
