# Refinements explaining a Fitch map

Given a Fitch map on ordered pairs of genes, such as a record of directed horizontal-transfer events, which rooted trees on the genes can carry set-valued edge labels that reproduce it?

**Setting.** Let $L$ be a finite set of genes, $N$ a finite set of transfer labels with power set $2^N$, and $\mathcal L=\{(x,y):x,y\in L,\ x\neq y\}$. All trees are rooted phylogenetic trees on $L$, so every inner vertex has at least two children. For such a tree $T$, $V(T)$ is its vertex set and $E(T)$ its edge set. $\mathrm{lca}_T(x,y)$ is the last common ancestor of $x$ and $y$, and $L(T(u))$ is the set of leaves below a vertex $u$. An edge labeling $\lambda:E(T)\to 2^N$ *explains* $\varepsilon:\mathcal L\to 2^N$ if, for each $k\in N$, $k\in\varepsilon(x,y)$ exactly when some edge on the path from $\mathrm{lca}_T(x,y)$ to $y$ carries $k$. Maps of this form are *Fitch maps*. They record directed horizontal-transfer (xenology) events and have a unique least-resolved tree $(T_\varepsilon,\lambda_\varepsilon)$. This tree explains $\varepsilon$, and with $\varepsilon$ still explained no edge can be contracted and no label can be removed from an edge. Write $\mathcal H(T)=\{L(T(u)):u\in V(T)\}$ for the hierarchy of clusters of $T$. A tree $T$ *refines* a tree $T'$ on the same leaf set if $T'$ is obtained from $T$ by contracting some inner edges, equivalently if $\mathcal H(T')\subseteq\mathcal H(T)$.

**Lemma.** Let $\varepsilon:\mathcal L\to 2^N$ be a Fitch map and $T$ a rooted phylogenetic tree on $L$. Then $(T,\lambda)$ explains $\varepsilon$ for some $\lambda$ iff $T$ refines $T_\varepsilon$.

## Sources

- Marc Hellmuth, Mira Michel, Nikolai N. Nøjgaard, David Schaller and Peter F. Stadler, "Combining Orthology and Xenology Data in a Common Phylogenetic Tree", in *Lecture Notes in Computer Science*, Springer International Publishing, 2021, 53–64, <https://doi.org/10.1007/978-3-030-91814-9_5>. Preprint version: arXiv:2107.01893 (2021), Lemma 3, <https://doi.org/10.48550/arXiv.2107.01893>.
