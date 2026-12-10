# Stability of a switching gene expression model

This page concerns a model of the protein level under a gene that switches between an inactive and an active state. Between switches, the level follows one of two one-dimensional flows. It asks how the distribution of the state of the model behaves for large times.

**Setting.** The state is $(x,i) \in \mathbb R\times\{1,2\}$. In state $i$ the protein level $x$ follows $x' = g_i(x)$, and the process switches from state $i$ to state $j$ at rate $q_{ji}(x)$. Densities on $\mathbb R\times\{1,2\}$ are taken with respect to the product of Lebesgue measure and counting measure. For a density $f$, $P(t)f$ is the density of the state at time $t$ when the initial state has density $f$. The operators $P(t)$ form a stochastic semigroup on $L^1(\mathbb R\times\{1,2\})$, and $\|\cdot\|$ is the norm of this space. A density $f_*$ is supported in $[x_1,x_2]\times\{1,2\}$ if $f_*(x,i) = 0$ for $x \notin [x_1,x_2]$.

**Theorem.** Let $x' = g_i(x)$, $i = 1,2$, be two smooth one-dimensional flows with points $x_1 < x_2$ such that $g_i > 0$ for $x < x_i$ and $g_i < 0$ for $x > x_i$, with continuous switching rates $q_{12}, q_{21} > 0$ on $S = [x_1,x_2]$. Then there is a density $f_*$ supported in $[x_1,x_2]\times\{1,2\}$ with $\|P(t)f - f_*\| \to 0$ for every initial density.

Almost all trajectories enter $S$, and states in $(x_1,x_2)$ are mutually reachable, so [Irreducibility of switching PDMPs from paths](irreducibility-of-switching-pdmps-from-paths.md) gives condition (a). Also $g_2 - g_1 > 0$ on $S$, so together with $q_{12}, q_{21} > 0$ Hörmander's condition holds on $S$, and [Hörmander's condition gives a kernel minorant](h-rmander-s-condition-gives-a-kernel-minorant.md) gives condition (b). Thus [Stability or sweeping from compact sets](stability-or-sweeping-from-compact-sets.md) applies on the compact set $S \times \{1,2\}$.

The positivity of the switching rates is needed, because Hörmander's condition at a point $x$ requires $q_{ij}(x) > 0$ for all $1 \le i, j \le k$. Without it the conclusion fails: with $q_{12} = q_{21} = 0$ there is no switching, each flow converges to its own equilibrium $x_i$, and the limit depends on the initial density.

## Sources

- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise Deterministic Markov Processes in Biological Models", in Springer Proceedings in Mathematics & Statistics (2015), 235–255, <https://doi.org/10.1007/978-3-319-12145-1_15>. Published version of arXiv:1512.02093, cited next; locators there refer to the arXiv version.
- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise deterministic Markov processes in biological models", arXiv (2015). Section 4 "Long time behavior", Example 1 "Gene expression". <https://doi.org/10.48550/arXiv.1512.02093>
