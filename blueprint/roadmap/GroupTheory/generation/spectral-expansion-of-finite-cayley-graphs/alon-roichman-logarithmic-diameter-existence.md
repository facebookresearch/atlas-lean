# Existence of logarithmic-size generating sets with logarithmic Cayley diameter

Every finite group $G$ of order $n \ge 2$ admits a symmetric generating set $S$ of size $O(\log n)$ whose Cayley graph has diameter $O(\log n)$.

There exist absolute constants $C_1, C_2 > 0$ such that for every finite group $G$ of order $n = |G| \ge 2$, there exists a symmetric generating set $S \subseteq G \setminus \{1\}$ with $|S| \le C_1 \log_2 n$ such that the undirected Cayley graph $\mathrm{Cay}(G, S)$ has diameter

$$\mathrm{diam}\bigl(\mathrm{Cay}(G, S)\bigr) \le C_2 \log_2 n.$$

This follows by taking a deterministic realization of the Alon–Roichman random Cayley multigraph with nontrivial normalized spectral parameter at most $1/2$ (discarding identity draws and duplicates cannot increase graph distances) and applying the logarithmic-diameter bound for spectral expanders.

## Depends on

- [Diameter and uniform eccentricity of a finite Cayley graph](../finite-cayley-and-schreier-graphs/cayley-graph-distance-and-word-length.md)

## Proof depends on

- [Diameter and uniform eccentricity of a finite Cayley graph](../finite-cayley-and-schreier-graphs/cayley-graph-distance-and-word-length.md)
- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Spectral expanders have logarithmic diameter](../../../GraphTheory/graph-families-and-operations/expander-graphs/logarithmic-diameter.md)
- [Alon–Roichman theorem on random Cayley graph expanders](alon-roichman-random-cayley-expanders.md)

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures Algorithms 5(2) (1994), 271–284, Section 1 and Theorem 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Birkhäuser (1994), Chapter 1, [DOI: 10.1007/978-3-0346-0332-4](https://doi.org/10.1007/978-3-0346-0332-4).
