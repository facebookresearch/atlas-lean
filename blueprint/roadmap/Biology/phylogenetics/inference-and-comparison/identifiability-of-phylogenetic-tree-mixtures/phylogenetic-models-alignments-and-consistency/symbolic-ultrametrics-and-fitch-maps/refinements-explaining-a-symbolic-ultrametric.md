# Refinements explaining a symbolic ultrametric

Given a symbolic ultrametric on pairs of genes, such as an orthology map, which rooted trees on the genes can carry inner-vertex labels that reproduce it at the last common ancestors of all pairs? How much freedom is left in choosing those labels?

**Setting.** Let $L$ be a finite set of genes, $M$ a finite set of labels and $\mathcal L=\{(x,y):x,y\in L,\ x\neq y\}$. All trees are rooted phylogenetic trees on $L$, so every inner vertex has at least two children. For such a tree $T$, $V(T)$ is its vertex set and $V^0(T)$ its set of inner vertices. $\mathrm{lca}_T(x,y)$ is the last common ancestor of $x$ and $y$, and $L(T(u))$ is the set of leaves below a vertex $u$. A tree $T$ with inner-vertex labels $t:V^0(T)\to M$ *explains* $\delta:\mathcal L\to M$ if $t(\mathrm{lca}_T(x,y))=\delta(x,y)$ for all $x\neq y$. Such $\delta$ is exactly a *symbolic ultrametric*: it is symmetric, has no induced $P_4$ pattern $\delta(x,y)=\delta(y,u)=\delta(u,v)\neq\delta(y,v)=\delta(x,v)=\delta(x,u)$, and takes at most two values on every triangle. It then has a unique least-resolved (discriminating) tree $(T_\delta,t_\delta)$. This tree explains $\delta$, no edge of it can be contracted with $\delta$ still explained, and adjacent inner vertices carry different labels. Write $\mathcal H(T)=\{L(T(u)):u\in V(T)\}$ for the hierarchy of clusters of $T$. A tree $T$ *refines* a tree $T'$ on the same leaf set if $T'$ is obtained from $T$ by contracting some inner edges, equivalently if $\mathcal H(T')\subseteq\mathcal H(T)$.

**Lemma.** Let $\delta:\mathcal L\to M$ be a symbolic ultrametric and $T$ a rooted phylogenetic tree on $L$. Then $(T,t)$ explains $\delta$ for some $t$ iff $T$ refines $T_\delta$, and then $t$ is unique.

## Sources

- Marc Hellmuth, Mira Michel, Nikolai N. Nøjgaard, David Schaller and Peter F. Stadler, "Combining Orthology and Xenology Data in a Common Phylogenetic Tree", in *Lecture Notes in Computer Science*, Springer International Publishing, 2021, 53–64, <https://doi.org/10.1007/978-3-030-91814-9_5>. Preprint version: arXiv:2107.01893 (2021), Lemma 2, <https://doi.org/10.48550/arXiv.2107.01893>.
