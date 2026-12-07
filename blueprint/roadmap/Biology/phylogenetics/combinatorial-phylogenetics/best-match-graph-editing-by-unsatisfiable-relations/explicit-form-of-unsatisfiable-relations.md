# Explicit form of unsatisfiable relations

Take a gene digraph colored by species and a partition of its genes into the leaf sets of a tree root's children. Which arc insertions and deletions does every tree with that root partition force in BMG editing, and can they be found without listing the trees?

**Setting.** Let $(\vec G=(V,E),\sigma)$ be a properly vertex-colored digraph (genes colored by species). For a leaf-colored tree $T$ on $V$ let $\vec G(T,\sigma)$ be its best match graph (BMG): $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ among genes of color $\sigma(y)$. For a partition $\mathscr{V}=\{V_1,\dots,V_k\}$ of $V$, $k\ge2$, let $\mathscr{T}(\mathscr{V})$ be the trees whose root's children have leaf sets exactly $V_1,\dots,V_k$. The **unsatisfiable relations** $U(\vec G,\mathscr{V})$ are the ordered pairs $(x,y)$ that must be edited for every $T\in\mathscr{T}(\mathscr{V})$ (arcs absent from every $\vec G(T,\sigma)$, or non-arcs present in every one), and $c(\vec G,\mathscr{V})=|U(\vec G,\mathscr{V})|$ is the **UR-cost** of the partition. For $W\subseteq V$, $\sigma(W)$ is the set of colors of the genes in $W$, and $W[s]$ is the set of genes in $W$ of color $s$. In the sets below, $V_i$ ranges over all parts of $\mathscr{V}$.

**Lemma.** $U(\vec G,\mathscr{V})$ is the disjoint union of

$$\begin{aligned}U_1&=\{(x,y)\in E:\ x\in V_i,\ y\notin V_i,\ \sigma(y)\in\sigma(V_i)\},\\ U_2&=\{(x,y)\notin E:\ x\in V_i,\ y\notin V_i,\ \sigma(y)\notin\sigma(V_i)\},\\ U_3&=\{(x,y)\notin E:\ x\ne y\in V_i,\ V_i[\sigma(y)]=\{y\}\},\end{aligned}$$

so it can be computed in $O(|V|^2)$ time without enumerating trees.

## Expansion

Whether $x$ in part $V_i$ has $y$ outside $V_i$ as a best match is decided at the root: if $V_i$ already contains a gene of color $\sigma(y)$, the last common ancestor inside $V_i$ is closer, so the arc must go ($U_1$); if not, every gene of that color is equally reachable only through the root, so the arc must exist ($U_2$). Inside a part, a gene that is the unique representative of its color in $V_i$ is a best match of every other gene of $V_i$ ($U_3$).

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Heuristic Algorithms for Best Match Graph Editing", arXiv:2103.07280 (2021), Lemma 1 (Section 5), <https://doi.org/10.48550/arXiv.2103.07280>.
