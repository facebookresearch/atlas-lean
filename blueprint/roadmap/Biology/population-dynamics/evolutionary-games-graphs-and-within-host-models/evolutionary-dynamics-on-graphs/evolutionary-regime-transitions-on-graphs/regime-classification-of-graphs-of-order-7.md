# Regime classification of graphs of order 7

This page records the evolutionary regime of every connected undirected graph with 7 vertices under the Birth–Death Moran process. It also asks whether a graph that amplifies selection for a small mutant advantage keeps doing so when the advantage becomes large.

**Moran process on a graph.** Let $G$ be a connected undirected graph on $V = \{1,\dots,N\}$, of order $N$, with degrees $d_i$ and $w_{ij} = 1/d_i$ for neighbours ($0$ otherwise). Mutants have fitness $r > 0$ and residents fitness $1$. The state is the set $S$ of mutant vertices, the total reproductive weight is $w_S(r) = r|S| + N - |S|$, and, for $j \notin S$ and $j \in S$ respectively,

$$P_{S,S\cup\{j\}}(r) = \frac{r\sum_{i\in S} w_{ij}}{w_S(r)},\qquad P_{S,S\setminus\{j\}}(r) = \frac{\sum_{i\notin S} w_{ij}}{w_S(r)}$$

(a reproducing individual is chosen proportionally to fitness and its offspring replaces a uniformly chosen neighbour). The state stays $S$ with the remaining probability $P_{S,S}(r)$, and $P_{S,S'}(r) = 0$ for every other $S'$. The fixation probabilities $\Phi_S(r)$ solve $\Phi_S = \sum_{S'}P_{S,S'}\Phi_{S'}$ with $\Phi_\emptyset = 0$, $\Phi_V = 1$, and $\Phi(r) = \frac1N\sum_i \Phi_{\{i\}}(r)$ is a rational function of $r$ with rational coefficients. For the well-mixed population

$$\Phi_0(r) = \frac{1 - r^{-1}}{1 - r^{-N}} = \frac{r^{N-1}}{r^{N-1} + \cdots + r + 1}.$$

For $r > 1$, $G$ is an amplifier at $r$ if $\Phi(r) > \Phi_0(r)$ and a suppressor if $\Phi(r) < \Phi_0(r)$; a transition is a fitness $r_c > 1$ where $\Phi - \Phi_0$ changes sign. A suppressor for every $r > 1$ is a suppressor at every $r > 1$. A suppressor with a unique transition to amplification has exactly one transition $r_c$, is a suppressor for $1 < r < r_c$ and an amplifier for $r > r_c$. An amplifier that becomes a suppressor at a unique $r_c$ has exactly one transition $r_c$, is an amplifier for $1 < r < r_c$ and a suppressor for $r > r_c$. Weak selection means a fitness $r$ close to $1$, and strong selection a large $r$. Fitness is frequency-independent because $r$ and $1$ do not depend on the number of mutants. Graphs are counted up to isomorphism.

**Theorem.** Counting connected undirected graphs up to isomorphism: Among the $853$ graphs of order $7$, exactly three are suppressors for every $r > 1$, $52$ are suppressors with a unique transition to amplification, and three are amplifiers that become suppressors at a unique $r_c$ (approximately $4.98$, $6.37$ and $24.79$), so amplification under weak selection need not persist under strong selection even with frequency-independent fitness.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying each linear equation by $w_S(r)$ clears denominators, so $\Phi(r)$ is the ratio of two integer polynomials; it is recovered exactly by solving the system at enough rational values of $r$ and interpolating, which turns the sign of $\Phi - \Phi_0$ into a polynomial root count on $(1,\infty)$. Amplifiers that turn into suppressors (for example friendship cycles and friendship stars of order $7$) show that the comparison with the well-mixed population can reverse as the selective advantage grows.

## Sources

- F. Alcalde Cuesta, P. González Sequeiros, Á. Lozano Rojo, "Evolutionary regime transitions in structured populations", PLoS ONE 13(11):e0200670 (2018), Introduction; Results, section 'Amplifiers and suppressors of order 7', Table 1 (row N = 7) and S1 Table, <https://doi.org/10.1371/journal.pone.0200670>, PMCID PMC6261048.
