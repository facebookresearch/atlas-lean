# Regime classification of graphs of order 6

This page records the evolutionary regime of every connected undirected graph with 6 vertices under the Birth–Death Moran process. It asks which of them are isothermal, amplifiers or suppressors, and which change regime as the mutant fitness grows.

**Moran process on a graph.** Let $G$ be a connected undirected graph on $V = \{1,\dots,N\}$, of order $N$, with degrees $d_i$ and $w_{ij} = 1/d_i$ for neighbours ($0$ otherwise). Mutants have fitness $r > 0$ and residents fitness $1$. The state is the set $S$ of mutant vertices, the total reproductive weight is $w_S(r) = r|S| + N - |S|$, and, for $j \notin S$ and $j \in S$ respectively,

$$P_{S,S\cup\{j\}}(r) = \frac{r\sum_{i\in S} w_{ij}}{w_S(r)},\qquad P_{S,S\setminus\{j\}}(r) = \frac{\sum_{i\notin S} w_{ij}}{w_S(r)}$$

(a reproducing individual is chosen proportionally to fitness and its offspring replaces a uniformly chosen neighbour). The state stays $S$ with the remaining probability $P_{S,S}(r)$, and $P_{S,S'}(r) = 0$ for every other $S'$. The fixation probabilities $\Phi_S(r)$ solve $\Phi_S = \sum_{S'}P_{S,S'}\Phi_{S'}$ with $\Phi_\emptyset = 0$, $\Phi_V = 1$, and $\Phi(r) = \frac1N\sum_i \Phi_{\{i\}}(r)$ is a rational function of $r$ with rational coefficients. For the well-mixed population

$$\Phi_0(r) = \frac{1 - r^{-1}}{1 - r^{-N}} = \frac{r^{N-1}}{r^{N-1} + \cdots + r + 1},$$

and $\Phi = \Phi_0$ iff $G$ is regular (isothermal), that is, all its degrees $d_i$ are equal. For $r > 1$, $G$ is an amplifier at $r$ if $\Phi(r) > \Phi_0(r)$ and a suppressor if $\Phi(r) < \Phi_0(r)$; a transition is a fitness $r_c > 1$ where $\Phi - \Phi_0$ changes sign. A suppressor for all $r > 1$ is a suppressor at every $r > 1$. A suppressor that becomes an amplifier at a unique critical fitness $r_c$ has exactly one transition $r_c$, is a suppressor for $1 < r < r_c$ and an amplifier for $r > r_c$. Graphs are counted up to isomorphism. The $\ell_6$ graph is obtained from the clique $K_4$ (the complete graph on $4$ vertices) by splitting its vertices into two pairs and adding two adjacent extra vertices, each joined to both vertices of one pair.

**Theorem.** Counting connected undirected graphs up to isomorphism, among the $112$ graphs of order $6$, five are isothermal, exactly one (the $\ell_6$ graph) is a suppressor for all $r > 1$, and six are suppressors that become amplifiers at a unique critical fitness.

## Depends on

- [Isothermal theorem, "if" direction](../../../isothermal-theorem-for-evolutionary-graph-dynami/average-fixation-eq-moran-fixation.md)

## Proof depends on

None.

## Expansion

Multiplying each linear equation by $w_S(r)$ clears denominators, so $\Phi(r)$ is the ratio of two integer polynomials; it is recovered exactly by solving the system at enough rational values of $r$ and interpolating, which turns the sign of $\Phi - \Phi_0$ into a polynomial root count on $(1,\infty)$.

## Sources

- F. Alcalde Cuesta, P. González Sequeiros, Á. Lozano Rojo, "Evolutionary regime transitions in structured populations", PLoS ONE 13(11):e0200670 (2018), Results, Table 1 (row N = 6) and the paragraph after it, <https://doi.org/10.1371/journal.pone.0200670>, PMCID PMC6261048.
