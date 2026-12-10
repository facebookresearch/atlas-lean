# Classification of quotient Fitch arcs

Take a gene tree and a compatible partition of its leaves into transfer-free classes. For two classes, must a transfer lie between them in a given direction, can it not, or may it? This page classifies the arcs of the quotient Fitch graph in this way.

**Setting.** Let $T$ be a rooted gene tree with leaf set $L$, inner vertices $V^0(T)$, and $H \subseteq E(T)$ a set of horizontal-transfer edges. Write $v \preceq u$ if $u$ lies on the path from $v$ to the root (the descendant order of $T$), and $v \prec u$ if also $v \neq u$. For a set $X$ of vertices, $\mathrm{lca}(X)$ is the $\preceq$-minimal vertex $u$ with $x \preceq u$ for all $x \in X$, and $\mathrm{lca}(x,y) = \mathrm{lca}(\{x,y\})$. The connected components of $T - H$ induce a partition $\mathcal{P}(T,H)$ of $L$ into transfer-free classes. The (directed) *Fitch graph* $\mathbb{F}(T,H)$ on $L$ has an arc $(x,y)$ if and only if the path from $\mathrm{lca}(x,y)$ to $y$ contains an edge of $H$. The quotient Fitch graph $\mathbb{F}(T,H)/\mathcal{P}$ has the classes as vertices and an arc $(A,B)$ if $\mathbb{F}(T,H)$ has an arc from some $x \in A$ to some $y \in B$. A partition $\mathcal{P}$ of $L$ is *compatible* with $T$ if $\mathcal{P} = \mathcal{P}(T,H)$ for some *separating set* $H$.

For compatible $(T,\mathcal{P})$:

- a pair $(A,B)$ of distinct classes is *essential*, *forbidden* or *ambiguous* according as $(A,B)$ is an arc of the quotient Fitch graph $\mathbb{F}(T,H)/\mathcal{P}$ for all, for no, or for some but not all separating sets $H$ (all arcs between $A$ and $B$ have the same status);
- the coloring $\varpi : V(T) \to \mathcal{P} \cup \{\emptyset\}$ sets $\varpi(v) = A$ if $v$ lies on the path between two leaves $x, y \in A$, and $\varpi(v) = \emptyset$ otherwise; $v$ is *colored* if $\varpi(v) \neq \emptyset$.

**Theorem.** Let $T$ and $\mathcal{P}$ be compatible, and let $A, B \in \mathcal{P}$ be distinct.

- $(A,B)$ is essential iff some colored $v \in V^0(T)$ satisfies $\mathrm{lca}(B) \prec v \preceq \mathrm{lca}(A \cup B)$;
- $(A,B)$ is forbidden iff $\mathrm{lca}(A) \prec \mathrm{lca}(B)$;
- $(A,B)$ is ambiguous iff $\mathrm{lca}(A)$ and $\mathrm{lca}(B)$ are incomparable and no such colored inner vertex exists.

## Expansion

Directing arcs reduces to asking whether a transfer must, may, or cannot occur on the path from $\mathrm{lca}(A \cup B)$ down to $\mathrm{lca}(B)$. If $\mathrm{lca}(A)$ lies below $\mathrm{lca}(B)$, the class $B$ spans the whole path and no transfer fits there. A colored vertex strictly inside the path forces one.

## Sources

- David Schaller, Marc Hellmuth and Peter F. Stadler, "Orientation of Fitch Graphs and Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees", SIAM Journal on Discrete Mathematics 37 (2023), 2172–2207, <https://doi.org/10.1137/22m150736x>; numbering as in arXiv:2112.00403: Theorem 2 (Main Result B).
