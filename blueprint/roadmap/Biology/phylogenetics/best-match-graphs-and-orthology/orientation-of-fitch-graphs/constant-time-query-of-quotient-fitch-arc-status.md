# Constant-time query of quotient Fitch arc status

Take a gene tree and a compatible partition of its leaves into transfer-free classes. For each ordered pair of classes, an arc between them can be forced, excluded or open. How fast can one decide this for every pair? This page gives the running time.

**Setting.** Let $T$ be a rooted gene tree with leaf set $L$ and $H \subseteq E(T)$ a set of horizontal-transfer edges. The connected components of $T - H$ induce a partition $\mathcal{P}(T,H)$ of $L$ into transfer-free classes. The (directed) *Fitch graph* $\mathbb{F}(T,H)$ on $L$ has an arc $(x,y)$ if and only if the path from $\mathrm{lca}_T(x,y)$ to $y$ contains an edge of $H$. Here $\mathrm{lca}_T(x,y)$ is the lowest vertex of $T$ that has both $x$ and $y$ below it. The quotient Fitch graph $\mathbb{F}(T,H)/\mathcal{P}$ has the classes as vertices and an arc $(A,B)$ if $\mathbb{F}(T,H)$ has an arc from some $x \in A$ to some $y \in B$. A partition $\mathcal{P}$ of $L$ is *compatible* with $T$ if $\mathcal{P} = \mathcal{P}(T,H)$ for some *separating set* $H$. We write $|L|$ for the number of leaves and $|\mathcal{P}|$ for the number of classes.

For compatible $(T,\mathcal{P})$, a pair $(A,B)$ of distinct classes is *essential*, *forbidden* or *ambiguous* according as $(A,B)$ is an arc of the quotient Fitch graph $\mathbb{F}(T,H)/\mathcal{P}$ for all, for no, or for some but not all separating sets $H$. Its *status* is which of these three holds.

**Theorem.** Let $T$ and $\mathcal{P}$ be compatible. After $O(|L|)$ preprocessing, the status of any pair $(A,B)$ can be queried in constant time, so all pairs are classified in $O(|L| + |\mathcal{P}|^2)$ time.

## Sources

- David Schaller, Marc Hellmuth and Peter F. Stadler, "Orientation of Fitch Graphs and Reconciliation-Free Inference of Horizontal Gene Transfer in Gene Trees", SIAM Journal on Discrete Mathematics 37 (2023), 2172–2207, <https://doi.org/10.1137/22m150736x>; numbering as in arXiv:2112.00403: Corollary 5.
