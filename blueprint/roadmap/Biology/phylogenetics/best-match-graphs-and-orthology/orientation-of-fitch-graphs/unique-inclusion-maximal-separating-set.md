# Unique inclusion-maximal separating set

Take a gene tree and a compatible partition of its leaves into transfer-free classes. Many sets of transfer edges can produce that partition. This page is about the largest such set and about the tree edges that it leaves out.

**Setting.** Let $T$ be a rooted gene tree with leaf set $L$ and $H \subseteq E(T)$ a set of horizontal-transfer edges. The connected components of $T - H$ induce a partition $\mathcal{P}(T,H)$ of $L$ into transfer-free classes. A partition $\mathcal{P}$ of $L$ is *compatible* with $T$ if $\mathcal{P} = \mathcal{P}(T,H)$ for some *separating set* $H$. A separating set is *inclusion-maximal* if no other separating set properly contains it. For compatible $(T,\mathcal{P})$, an edge $vw \in E(T)$ is *forbidden* if $vw \notin H$ for every separating set $H$.

**Proposition.** Let $T$ and $\mathcal{P}$ be compatible. There is a unique inclusion-maximal separating set $H^*$, and $vw \notin H^*$ iff $vw$ is forbidden.

## Sources

- David Schaller, Marc Hellmuth and Peter F. Stadler, "Orientation of Fitch Graphs and Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees", SIAM Journal on Discrete Mathematics 37 (2023), 2172–2207, <https://doi.org/10.1137/22m150736x>; numbering as in arXiv:2112.00403: the proposition on the uniqueness of $H^*$ (credited to Hellmuth et al., Cor. 7.7) and Corollary 1.
