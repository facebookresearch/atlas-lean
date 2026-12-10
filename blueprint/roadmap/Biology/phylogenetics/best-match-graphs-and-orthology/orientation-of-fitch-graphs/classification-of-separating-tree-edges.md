# Classification of separating tree edges

Take a rooted gene tree and a partition of its leaves into transfer-free classes. Which tree edges must carry a horizontal transfer, which cannot, and which may? This page answers that question with a vertex coloring of the tree.

**Setting.** Let $T$ be a rooted gene tree with leaf set $L$ and $H \subseteq E(T)$ a set of horizontal-transfer edges. The connected components of $T - H$ induce a partition $\mathcal{P}(T,H)$ of $L$ into transfer-free classes. A partition $\mathcal{P}$ of $L$ is *compatible* with $T$ if $\mathcal{P} = \mathcal{P}(T,H)$ for some *separating set* $H$. We write $vw$ for the edge of $T$ that joins a vertex $v$ to its child $w$.

For compatible $(T,\mathcal{P})$:

- an edge $h \in E(T)$ is *essential* if $h \in H$ for every separating set $H$, *forbidden* if $h \notin H$ for every separating set, and *ambiguous* otherwise;
- the coloring $\varpi : V(T) \to \mathcal{P} \cup \{\emptyset\}$ sets $\varpi(v) = A$ if $v$ lies on the path between two leaves $x, y \in A$, and $\varpi(v) = \emptyset$ otherwise; $v$ is *colored* if $\varpi(v) \neq \emptyset$.

**Theorem.** Let $T$ and $\mathcal{P}$ be compatible. An edge $vw \in E(T)$ is essential iff $\emptyset \neq \varpi(v) \neq \varpi(w) \neq \emptyset$, forbidden iff $\emptyset \neq \varpi(v) = \varpi(w)$, and ambiguous otherwise.

## Expansion

A colored vertex lies on a path between two members of one class, so no transfer edge may sit on that path. Between two vertices with different colors some transfer must separate the classes, and there is exactly one edge to put it on.

## Sources

- David Schaller, Marc Hellmuth and Peter F. Stadler, "Orientation of Fitch Graphs and Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees", SIAM Journal on Discrete Mathematics 37 (2023), 2172–2207, <https://doi.org/10.1137/22m150736x>; numbering as in arXiv:2112.00403: Theorem 1 (Main Result A).
