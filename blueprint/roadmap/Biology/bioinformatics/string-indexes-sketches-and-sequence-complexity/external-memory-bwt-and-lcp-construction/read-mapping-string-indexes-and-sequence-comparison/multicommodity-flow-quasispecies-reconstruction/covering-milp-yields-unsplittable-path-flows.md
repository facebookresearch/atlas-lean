# Covering MILP yields unsplittable path flows

This page concerns the mixed-integer covering program on the forked read graph that reconstructs amplicon quasispecies with at most $k$ variants. It asks what the program's constraints imply about the shape of each variant's flow and how variant frequencies are read from the flows.

The forked read graph $H$ is a directed graph from a source $s$ to a sink $t$, obtained from the read graph of an overlapping set of amplicons by replacing each bipartite clique by a fork vertex ([Forked read graph with p+q edges per clique](forked-read-graph-with-p-q-edges-per-clique.md)). Each edge $uv$ of $H$ carries a demand $d(uv)$, equal to the within-amplicon frequency of the read at its non-fork end, with $d = 0$ on source edges $(s,u)$ and sink edges. Every full-length variant is an $(s,t)$-path of $H$. Let $k$ be an upper bound on the number of variants. For each variant (commodity) $i = 1, \dots, k$ and each edge $uv$ of $H$, $g^i_{uv} \in [0,1]$ is the value of flow $i$ on edge $uv$, and $f^i_{uv} \in \{0,1\}$ indicates whether flow $i$ may use that edge. All sums run over edges of $H$.

The covering problem, with at most $k$ variants, flows $g^i$ and indicators $f^i$, is the program

$$\min \sum_{i=1}^k \sum_{(s,u)} g^i_{su} \quad \text{s.t.} \quad \sum_{i} g^i_{uv} \ge d(uv), \quad \sum_{u} g^i_{uv} = \sum_{w} g^i_{vw}\ (v \ne s, t), \quad \sum_{u} f^i_{vu} \le 1, \quad f^i_{uv} \ge g^i_{uv}, \quad f^i_{uv} \in \{0,1\}, \ g^i_{uv} \in [0,1].$$

A feasible solution is a choice of all $g^i_{uv}$ and $f^i_{uv}$ that satisfies these constraints. The constraint $\sum_{u} f^i_{vu} \le 1$, for each vertex $v$ and each $i$, is the out-degree constraint on $f^i$. A simple $(s,t)$-path is a directed path of $H$ from $s$ to $t$ that visits no vertex twice. Flow $i$ is unsplittable when the edges $uv$ with $g^i_{uv} > 0$ form one such path, so that at no vertex does flow $i$ leave along two edges. For each $i$ whose flow is not zero on every edge, $P_i$ denotes the set of edges $uv$ of $H$ with $g^i_{uv} > 0$. In the frequency formula, $j$ runs over the variants $1, \dots, k$, and $g^j_{su}$ is the value of flow $j$ on the source edge $(s,u)$.

**Proposition.** In every feasible solution of the covering problem, the out-degree constraint on $f^i$ makes each commodity an unsplittable flow along a single simple $(s,t)$-path $P_i$ in this sense: for each $i$, the flow $g^i$ is either zero on every edge of $H$, or it takes one constant positive value on all edges of a simple $(s,t)$-path $P_i$ and is zero on every other edge. When the total source flow $\sum_{j}\sum_{(s,u)} g^j_{su}$ is positive, variant $i$ has estimated frequency $\sum_{(s,u)} g^i_{su} \big/ \sum_{j}\sum_{(s,u)} g^j_{su}$, which is zero for a commodity whose flow is zero.

## Expansion

The mixed-integer program finds a minimum-total-frequency set of variants whose paths cover every observed read with at least its observed frequency (a covering formulation).

## Sources

- P. Skums, N. Mancuso, A. Artyomenko, B. Tork, I. Mandoiu, Y. Khudyakov, A. Zelikovsky, "Reconstruction of viral population structure from next-generation sequencing data using multicommodity flows", BMC Bioinformatics 14 (Suppl 9) (2013) S2, Methods ("AmpMCF algorithm"), Problem 1 and Eqs. 1–9, <https://doi.org/10.1186/1471-2105-14-S9-S2>, PMCID PMC3698000.
