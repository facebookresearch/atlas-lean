# Asymptotics in the simplified loop-energy model

This page concerns how fast the weighted counts of RNA secondary structures grow in a simplified loop-energy model that assigns one energy to each loop type. It also covers the irreducible structures among them. These counts are the input for counting sparsification candidates under loop energies.

**Setting.** Secondary structures are RNA structures of genus $0$ (diagrams over one backbone without crossing arcs, each vertex in at most one arc). A structure is irreducible if it cannot be cut between two vertices without cutting an arc. The simplified loop-energy model gives loop energies $f = -0.5$ to a hairpin loop (enclosing no arc), $1$ to an interior loop (enclosing exactly one arc, including bulges and stacks) and $-5$ to a multi-loop (enclosing at least two arcs).

Let $\mathbf{F}^*_0$ be the weighted generating function of irreducible secondary structures and $\mathbf{F}_0$ that of all secondary structures, defined by

$$\mathbf{F}^*_0(z) = \frac{6}{16}\Big[e^{0.5}z^2\frac{z}{1-z} + e^{1}z^2\Big(\frac{1}{1-z}\Big)^2\mathbf{F}^*_0(z) + e^{-5}z^2\,\frac{\big(\mathbf{F}^*_0(z)\tfrac{1}{1-z}\big)^2}{1 - \mathbf{F}^*_0(z)\tfrac{1}{1-z}}\,\frac{1}{1-z}\Big], \qquad \mathbf{F}_0(z) = \frac{1}{1-z}\,\frac{1}{1 - \mathbf{F}^*_0(z)\tfrac{1}{1-z}},$$

with $\mathbf{F}^*_0$ the unique power-series solution of the first equation. Write $\mathbf{f}^*_0(n)$ and $\mathbf{f}_0(n)$ for the coefficients of $z^n$ in $\mathbf{F}^*_0(z)$ and $\mathbf{F}_0(z)$.

**Lemma.** Let $\mathbf{F}^*_0$ and $\mathbf{F}_0$ be as above. Then $\mathbf{f}^*_0(n) \sim \alpha n^{-3/2}\gamma^n$ and $\mathbf{f}_0(n) \sim \beta n^{-3/2}\gamma^n$ for constants $\alpha, \beta > 0$ and a growth rate $\gamma > 1$ (the dominant singularity of $\mathbf{F}_0$ is $1/\gamma$).

The source prints $\alpha \approx 0.24$, $\beta \approx 2.88$ and $\gamma \approx 2.1673$. This page omits these values because they do not follow from the defining equations above. Iterating both equations as power series gives $\mathbf{f}^*_0(n)/\mathbf{f}_0(n) \approx 0.0023$ at $n = 250$, with growth rate about $2.17$, so $\alpha/\beta \approx 0.002$.

## Sources

- Fenix WD Huang, Christian M Reidys, "On the combinatorics of sparsification", Algorithms for Molecular Biology 7 (2012), 28, <https://doi.org/10.1186/1748-7188-7-28>. Published version of arXiv:1201.0308, cited next; locators there refer to the arXiv version.
- Fenix W. D. Huang, Christian M. Reidys, "On the combinatorics of sparsification", arXiv (2011). Lemma 4. <https://doi.org/10.48550/arXiv.1201.0308>
