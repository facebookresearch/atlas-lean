# Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$

Boundary clutching morphisms glue families of lower-type stable marked curves along pairs of marked sections to form nodal curves in $\overline{\mathcal{M}}_{g,n}$, generating the recursive boundary structure of the moduli spaces.

Let $g, n \ge 0$ satisfy $2g - 2 + n > 0$. The two elementary one-node clutching morphisms are:

1. **Non-separating (self-gluing) clutching** (for $g \ge 1$):

$$\xi_{\mathrm{irr}} \colon \overline{\mathcal{M}}_{g-1, n+2} \longrightarrow \overline{\mathcal{M}}_{g,n},$$

obtained by identifying the last two marked sections $\sigma_{n+1}$ and $\sigma_{n+2}$ transversely into a single non-separating node;
2. **Separating (reducible) clutching**: for each $0 \le h \le g$ and subset $S \subseteq \{1, \dots, n\}$ satisfying $2h - 1 + |S| > 0$ and $2(g - h) - 1 + |S^c| > 0$ (where $S^c = \{1, \dots, n\} \setminus S$),

$$\xi_{h,S} \colon \overline{\mathcal{M}}_{h, S \cup \{\star\}} \times \overline{\mathcal{M}}_{g-h, S^c \cup \{\bullet\}} \longrightarrow \overline{\mathcal{M}}_{g,n},$$

obtained by identifying the extra marked sections $\sigma_\star$ and $\sigma_\bullet$ transversely into a separating node.

More generally, for any stable graph $\Gamma = (V, H, L, g, v, \iota) \in G_{g,n}$, iterating node gluing along all edges $e \in E(\Gamma)$ produces the finite unramified **graph clutching morphism**

$$\xi_\Gamma \colon \overline{\mathcal{M}}_\Gamma := \prod_{x \in V(\Gamma)} \overline{\mathcal{M}}_{g(x), n(x)} \longrightarrow \overline{\mathcal{M}}_{g,n}.$$

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Stable Graph](../../../not-yet-classified/universal-curve-stability/stable-graph.md)
- [Curve Gluing](../../../not-yet-classified/stable-graph-curve-gluing/curve-gluing.md)
- [Graph Clutching Data](../../../not-yet-classified/graph-clutching-models/graph-clutching-data.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Dual graph assignment and finiteness of stable graphs of type $(g, n)$](dual-graph-finiteness-and-bounds.md)
- [Stable Graph](../../../not-yet-classified/universal-curve-stability/stable-graph.md)
- [Curve Gluing](../../../not-yet-classified/stable-graph-curve-gluing/curve-gluing.md)
- [Graph Clutching Data](../../../not-yet-classified/graph-clutching-models/graph-clutching-data.md)

## Sources

- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §3, Theorem 3.4 and Corollary 3.9, pp. 190–198, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XII, §10, pp. 295–305, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
