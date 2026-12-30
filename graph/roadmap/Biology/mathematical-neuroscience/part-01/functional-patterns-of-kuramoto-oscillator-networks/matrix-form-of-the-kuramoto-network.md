# Matrix form of the Kuramoto network

Let $V$ be a finite set of oscillators and $E$ a finite set of edges, where each edge $e$ runs from an oscillator $\mathrm{tail}(e)$ to an oscillator $\mathrm{head}(e)$; loops and parallel edges are allowed. Let each edge $e$ have a real weight $\delta_e$, and let $A$ be the [coupling matrix](../../coupled-oscillators/edge-coupling-matrix.md) of these weights: $A_{ij}$ is the sum of $\delta_e$ over the edges $e$ joining $i$ and $j$, in either direction. For natural frequencies $\omega \in \mathbb R^V$ and phases $\theta \in \mathbb R^V$, the [vector field of the Kuramoto network](../../coupled-oscillators/kuramoto-network-field.md) has the entries

$$F_i(\theta) = \omega_i + \sum_{j \in V} A_{ij}\sin(\theta_j - \theta_i), \qquad i \in V.$$

Let $B \in \mathbb R^{V \times E}$ be the [incidence matrix](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/oriented-incidence.md) of the network, with $+1$ at the head and $-1$ at the tail of each edge: the column of an edge $e$ that is not a loop is $+1$ at $\mathrm{head}(e)$, $-1$ at $\mathrm{tail}(e)$ and $0$ elsewhere, and the column of a loop is $0$. Let $x \in \mathbb R^E$ be the phase differences $x_e = \theta_{\mathrm{head}(e)} - \theta_{\mathrm{tail}(e)}$ on the edges, and let $D(x) = \mathrm{diag}(\sin x_e)$ be their [sine matrix](../../coupled-oscillators/phase-sine-matrix.md). Then

$$F(\theta) = \omega - B\,D(x)\,\delta.$$

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Methods, "Matrix form of Eq. (1) and phase-locked solutions", <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for an undirected graph with edges $(i, j)$, $i < j$, oriented from $i$ to $j$.
