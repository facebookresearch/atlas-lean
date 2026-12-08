# F-moves preserve minimum decycling sets

This page is about the F-move, a local operation that exchanges the $k$-mers ending with a $(k-1)$-mer $f$ for the $k$-mers starting with $f$. It asks whether applying a valid F-move to a minimum decycling set of the de Bruijn graph gives again a minimum decycling set.

**De Bruijn graph and decycling sets.** Let $D_k$ be the de Bruijn graph of order $k$ over an alphabet $\Sigma$ of size $\sigma$: its nodes are the $\sigma^k$ $k$-mers, with an edge $x \to y$ when the length-$(k-1)$ suffix of $x$ equals the prefix of $y$. A set $M$ of $k$-mers is a **decycling set** (an unavoidable set, or universal hitting set for all lengths) if $D_k \setminus M$ is acyclic.

**Minimum decycling sets.** A **minimum decycling set** (MDS) is a decycling set of smallest size. The cycles of $D_k$ obtained by rotating a $k$-mer (pure cycling registers) partition the nodes, so every decycling set meets every rotation class. By the theorems of Mykkeltveit and Champarnaud, an MDS contains exactly one $k$-mer per rotation class, and its size is the number of necklaces of length $k$.

**Companions and F-moves.** For $f \in \Sigma^{k-1}$ the left companions are $\mathrm{lc}(f) = \{af : a \in \Sigma\}$ and the right companions are $\mathrm{rc}(f) = \{fa : a \in \Sigma\}$; every left companion of $f$ has an edge to every right companion of $f$. An **F-move** at $f$ replaces the left companions by the right companions,

$$
fM = \big(M \setminus \mathrm{lc}(f)\big) \cup \mathrm{rc}(f), \qquad \text{valid when } \mathrm{lc}(f) \subseteq M .
$$

The order of the two operations matters only when $f=a^{k-1}$ is a homopolymer: then $af=fa=a^k$ lies in both companion sets and must stay in $fM$. The source writes $fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging the left companions for the right ones; read as $\big(M\cup\mathrm{rc}(f)\big)\setminus\mathrm{lc}(f)$, it would drop $a^k$ and leave the loop $a^k\to a^k$, for example for $\sigma=k=2$, $M=\{00,10,11\}$ and $f=0$.

**Proposition.** If $M$ is an MDS and $\mathrm{lc}(f) \subseteq M$, then $fM$ is an MDS.

## Expansion

For preservation, the companions of $f$ form a complete bipartite block $K_{\sigma,\sigma}$. Any cycle through a right companion $fa$ enters it from some left companion, so with all of $\mathrm{lc}(f)$ removed no cycle passes through the block. Swapping in $\mathrm{rc}(f)$ blocks exactly the same cycles, and the swap keeps one $k$-mer per rotation class, because $af$ and $fa$ are rotations of each other. Sets reachable from the Mykkeltveit MDS by F-moves and I-moves form a graph on MDSs, and the paper conjectures that this graph is connected, so all MDSs can be enumerated by these local moves.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 4.1, Proposition 2 (F-moves preserve decycling sets); open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), <https://doi.org/10.48550/arXiv.2311.03592>.
- J. Mykkeltveit, "A proof of Golomb's conjecture for the de Bruijn graph", Journal of Combinatorial Theory, Series B 13 (1972), 40–45, <https://doi.org/10.1016/0095-8956(72)90006-8>.
