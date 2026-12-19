# Exactness and theta-body containment of the Lovász–Schrijver hierarchy

The Lovász–Schrijver operators satisfy $P_I \subseteq N_+(P) \subseteq N(P) \subseteq P$, recover the exact $0/1$ integer hull in at most $n$ iterations, and a single $N_+$ round applied to the edge-relaxation of the stable-set polytope already lies inside Lovász's theta body.

Let $n \ge 1$ and let $P \subseteq [0, 1]^n$ be a polytope with $0/1$ integer hull $P_I = \operatorname{conv}(P \cap \{0, 1\}^n)$.

1. (**Monotonicity and validity**) $P_I \subseteq N_+(P) \subseteq N(P) \subseteq P$, and both $N(P)$ and $N_+(P)$ are compact convex sets (with $N(P)$ a polytope).
2. (**Single-variable integrality and finite exactness**) For every $i \in \{1, \dots, n\}$, $N(P)$ is contained in $\operatorname{conv}((P \cap \{x_i = 0\}) \cup (P \cap \{x_i = 1\}))$. By induction on the number of integral coordinates,

$$
N_+^n(P) = N^n(P) = P_I.
$$

3. (**Containment in Lovász's theta body**) Let $G = (V, E)$ be a finite simple graph on $n$ vertices and let $\mathrm{FRAC}(G)$ be the fractional stable-set polytope of $x \in [0, 1]^V$ with $x_u + x_v \le 1$ on every edge. Then

$$
\mathrm{STAB}(G) \subseteq N_+(\mathrm{FRAC}(G)) \subseteq \mathrm{TH}(G),
$$

where $\mathrm{TH}(G)$ is Lovász's theta body; in particular, one round of $N_+$ implies all clique inequalities and odd-hole inequalities, and already equals $\mathrm{STAB}(G)$ on every perfect graph.

## Proof idea

For $x \in P \cap \{0, 1\}^n$, the rank-one matrix $Y = (1, x)^\top (1, x)$ is positive semidefinite and belongs to $M_+(K(P))$, proving $P_I \subseteq N_+(P) \subseteq N(P)$. Given $Y \in M(K(P))$ and any index $i$, the decomposition $Y e_0 = Y e_i + Y(e_0 - e_i)$ expresses $(1, x)$ as a convex combination of $Y e_i / x_i \in K(P) \cap \{x_0 = 1,\; x_i = 1\}$ (when $x_i > 0$) and $Y(e_0 - e_i) / (1 - x_i) \in K(P) \cap \{x_0 = 1,\; x_i = 0\}$ (when $x_i < 1$). Applying this property inductively fixes one coordinate per round and gives $N^n(P) = P_I$. For (3), if $Y \in M_+(K(\mathrm{FRAC}(G)))$, then $Y_{uv} = 0$ for every edge $\{u, v\} \in E$ (from $x_u + x_v \le 1$ applied to column $Y e_u$ and nonnegativity of $Y$), and the positive semidefiniteness of $Y$ with $Y_{00} = 1$ and $Y_{0v} = Y_{vv} = x_v$ directly exhibits a feasible matrix in $\mathrm{TH}(G)$.

## Depends on

- [Lovász–Schrijver matrix lift-and-project operators](lovasz-schrijver-matrix-lift-operators.md)
- [Theta body](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/th.md)
- [Stable set polytope](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/stab.md)

## Proof depends on

- [Lovász–Schrijver matrix lift-and-project operators](lovasz-schrijver-matrix-lift-operators.md)
- [Theta body](../../../GraphTheory/graph-invariants-and-labelings/theta-function-of-a-graph/th.md)
- [Lovász-Schrijver proof systems LS and LS+](../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/lovasz-schrijver-proof-systems.md)

## Sources

- L. Lovász and A. Schrijver, "Cones of matrices and set-functions and 0-1 optimization", *SIAM Journal on Optimization* 1(2) (1991), 166–190 (§1–2), <https://doi.org/10.1137/0801013>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 10, <https://doi.org/10.1007/978-3-319-11008-0>
