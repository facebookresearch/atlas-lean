# Loop-energy expected candidates are quadratic

This page asks how many intervals are, on average, candidates of the interval-splitting rule when RNA secondary structures are folded by sparsified dynamic programming in a simplified loop-energy model. It works under an assumption about how often optimal sub-structures are irreducible.

**Setting.** In dynamic-programming folding, the optimal score $W_{i,j}$ of the interval $[i,j]$ is computed by the splitting rule $\Lambda^*$, $W_{i,j} = \max_k\{L_{i,k} + L_{k+1,j}\}$, where $L_v$ is the optimal solution (score) over $v$. An interval $v$ with optimal solution $L_v$ is a **$\Lambda$-candidate** if $L_v > L_{v_1} + L_{v_2}$ for every proper split $v = v_1 \dot\cup v_2$ produced by $\Lambda$. Let $\Omega(n) = \sum_{m=1}^n(n - m + 1)$ be the number of intervals of a sequence of length $n$.

Secondary structures are RNA structures of genus $0$ (diagrams over one backbone without crossing arcs, each vertex in at most one arc). A structure is irreducible if it cannot be cut between two vertices without cutting an arc. The simplified loop-energy model gives loop energies $f = -0.5$ (hairpin), $1$ (interior) and $-5$ (multi-loop). In this model, $\mathbf{F}^*_0$ is the weighted generating function of irreducible secondary structures and $\mathbf{F}_0$ that of all secondary structures, defined by

$$\mathbf{F}^*_0(z) = \frac{6}{16}\Big[e^{0.5}z^2\frac{z}{1-z} + e^{1}z^2\Big(\frac{1}{1-z}\Big)^2\mathbf{F}^*_0(z) + e^{-5}z^2\,\frac{\big(\mathbf{F}^*_0(z)\tfrac{1}{1-z}\big)^2}{1 - \mathbf{F}^*_0(z)\tfrac{1}{1-z}}\,\frac{1}{1-z}\Big], \qquad \mathbf{F}_0(z) = \frac{1}{1-z}\,\frac{1}{1 - \mathbf{F}^*_0(z)\tfrac{1}{1-z}},$$

with $\mathbf{F}^*_0$ the unique power-series solution of the first equation. Write $\mathbf{f}^*_0(n)$ and $\mathbf{f}_0(n)$ for their coefficients of $z^n$. Let $\alpha, \beta > 0$ be the constants with $\mathbf{f}^*_0(n) \sim \alpha n^{-3/2}\gamma^n$ and $\mathbf{f}_0(n) \sim \beta n^{-3/2}\gamma^n$ given by [Asymptotics in the simplified loop-energy model](asymptotics-in-the-simplified-loop-energy-model.md).

An mfe (minimum free energy, that is, optimal) structure over an interval realizes the optimal score of that interval. Mfe irreducibility over an interval of length $m$ means that the mfe secondary structure over that interval is irreducible. Let $\mathbb{E}_0(n)$ be the expected number of $\Lambda^*$-candidates among the $\Omega(n)$ intervals of a sequence of length $n$ in this model.

**Theorem.** In the simplified loop-energy model, if mfe irreducibility has probability $\mathbf{f}^*_0(m)/\mathbf{f}_0(m)$ then $\mathbb{E}_0(n) = \Theta(n^2)$ with $\mathbb{E}_0(n)/\Omega(n) \to \alpha/\beta$.

The source prints $\alpha/\beta \approx 0.08$ and a predicted $91\%$ time reduction. This page omits these values because they do not follow from the defining equations above. Iterating both equations as power series gives $\mathbf{f}^*_0(n)/\mathbf{f}_0(n) \approx 0.0023$ at $n = 250$, with growth rate about $2.17$, so $\alpha/\beta \approx 0.002$.

## Sources

- Fenix WD Huang, Christian M Reidys, "On the combinatorics of sparsification", Algorithms for Molecular Biology 7 (2012), 28, <https://doi.org/10.1186/1748-7188-7-28>. Published version of arXiv:1201.0308, cited next; locators there refer to the arXiv version.
- Fenix W. D. Huang, Christian M. Reidys, "On the combinatorics of sparsification", arXiv (2011). Theorem 4. <https://doi.org/10.48550/arXiv.1201.0308>
