# Multiple regime transitions from order 8 on

This page asks whether a connected undirected graph with at most 10 vertices can switch between amplification and suppression of selection more than once as the mutant fitness increases. It also asks what that means for reading a graph's regime from a bounded fitness range.

**Moran process on a graph.** Let $G$ be a connected undirected graph on $V = \{1,\dots,N\}$, of order $N$, with degrees $d_i$ and $w_{ij} = 1/d_i$ for neighbours ($0$ otherwise). Mutants have fitness $r > 0$ and residents fitness $1$. The state is the set $S$ of mutant vertices, the total reproductive weight is $w_S(r) = r|S| + N - |S|$, and, for $j \notin S$ and $j \in S$ respectively,

$$P_{S,S\cup\{j\}}(r) = \frac{r\sum_{i\in S} w_{ij}}{w_S(r)},\qquad P_{S,S\setminus\{j\}}(r) = \frac{\sum_{i\notin S} w_{ij}}{w_S(r)}$$

(a reproducing individual is chosen proportionally to fitness and its offspring replaces a uniformly chosen neighbour). The state stays $S$ with the remaining probability $P_{S,S}(r)$, and $P_{S,S'}(r) = 0$ for every other $S'$. The fixation probabilities $\Phi_S(r)$ solve $\Phi_S = \sum_{S'}P_{S,S'}\Phi_{S'}$ with $\Phi_\emptyset = 0$, $\Phi_V = 1$, and $\Phi(r) = \frac1N\sum_i \Phi_{\{i\}}(r)$. For the well-mixed population

$$\Phi_0(r) = \frac{1 - r^{-1}}{1 - r^{-N}} = \frac{r^{N-1}}{r^{N-1} + \cdots + r + 1}.$$

For $r > 1$, $G$ is an amplifier at $r$ if $\Phi(r) > \Phi_0(r)$ and a suppressor if $\Phi(r) < \Phi_0(r)$; a transition is a fitness $r_c > 1$ where $\Phi - \Phi_0$ changes sign. The regime of $G$ at $r$ is whether it is an amplifier or a suppressor there. A graph has two or more transitions when $\Phi - \Phi_0$ changes sign at two or more fitnesses $r_c > 1$. Suppressor–amplifier–suppressor names a graph that is a suppressor just above $r = 1$, then an amplifier, then a suppressor again; amplifier–suppressor–amplifier names the reverse pattern; a triple transition is three transitions.

**Theorem.** (Exhaustive over all connected undirected graphs with $N \le 10$.) From order $8$ on there are graphs with two or more transitions (suppressor–amplifier–suppressor, amplifier–suppressor–amplifier, and triple transitions); hence the regime of a graph cannot in general be inferred from simulations over a bounded fitness range.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Alcalde Cuesta, P. González Sequeiros, Á. Lozano Rojo, "Evolutionary regime transitions in structured populations", PLoS ONE 13(11):e0200670 (2018), Introduction; Results, section 'Amplifiers and suppressors of order 8 and more' and Table 1 (rows N = 8 to 10); Discussion, <https://doi.org/10.1371/journal.pone.0200670>, PMCID PMC6261048.
