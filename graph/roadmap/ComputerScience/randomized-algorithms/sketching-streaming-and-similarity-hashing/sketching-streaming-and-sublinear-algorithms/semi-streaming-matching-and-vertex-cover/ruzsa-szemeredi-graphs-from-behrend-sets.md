# Dense bipartite Ruzsa-Szemerédi graphs from Behrend's progression-free sets

There is an absolute constant $C > 0$ such that for every $n \ge 3$ there is an $n$-vertex graph with at least $n^2 e^{-C\sqrt{\log n}}$ edges in which every edge lies on a unique triangle (Zhao, Corollary 2.5.2). Explicitly (Zhao, proof of Theorem 2.4.1): if $A \subseteq [N]$ contains no non-trivial three-term arithmetic progression and $M = 2N + 1$, the tripartite graph whose parts $X$, $Y$, $Z$ are copies of $\mathbb{Z}/M\mathbb{Z}$, with $(x, y) \in X \times Y$ an edge when $y - x \in A$, $(y, z) \in Y \times Z$ an edge when $z - y \in A$ and $(x, z) \in X \times Z$ an edge when $(z - x)/2 \in A$, has $3M = 6N + 3$ vertices and $3M|A|$ edges, and its triangles are exactly the triples $(x, x + a, x + 2a)$ with $a \in A$; Behrend's construction gives such an $A$ with $|A| \ge N e^{-C\sqrt{\log N}}$ for every $N \ge 1$ (Zhao, Theorem 2.5.1).


## Proof sketch

Every edge of the tripartite graph determines the apex $x$ and the difference $a$ of its triangle, and a triangle $(x, y, z)$ satisfies $y - x = a$, $z - y = c$ and $z - x = 2b$ with $a, b, c \in A$ and $a + c = 2b$; since $A \subseteq [N]$ and $M = 2N + 1$, this holds in $\mathbb{Z}$, so progression-freeness forces $a = b = c$. For the bipartite form in the Expansion, the $Y$–$Z$ edge $(y, y + a)$ lies in $M_x$ exactly for $x = y - a$, so the $M_x$ partition the $Y$–$Z$ edges, and each is a matching because $a \mapsto x + a$ and $a \mapsto x + 2a$ are injective. If an edge joined the left endpoint $x + a$ and the right endpoint $x + 2b$ of edges of $M_x$, its difference $c = 2b - a$ would lie in $A$ with $a + c = 2b$, so $a = b = c$ and the edge is in $M_x$, proving inducedness. Behrend's construction picks the points of a large sphere in a cube and reads them in a large base.

## Expansion

Derived here, not stated in the cited sources (bipartite form): In this graph, for $x \in \mathbb{Z}/M\mathbb{Z}$ let $M_x = \{(x + a, \, x + 2a) : a \in A\}$ be the $Y$–$Z$ edges of the triangles with apex $x$. The matchings $M_x$ partition the $Y$–$Z$ edges, and each is an induced matching of the bipartite graph between $Y$ and $Z$, so that graph is an $(|A|, M)$-Ruzsa–Szemerédi graph with $M$ vertices on each side; for nonempty $A$ (Behrend's set is nonempty) this gives bipartite Ruzsa–Szemerédi graphs with $r \ge N e^{-C\sqrt{\log N}}$ and $t = 2N + 1$.

## Depends on

- [Ruzsa-Szemerédi graphs: edge sets partitioned into large induced matchings](ruzsa-szemeredi-graphs.md)

## Proof depends on

- [Sets of naturals without three-term progressions](../../../../../Combinatorics/additive-combinatorics/progressions-dense-sets/arithmetic-progressions-and-progression-free-set/is-apof-length-free-three.md)
- [Behrend's lemma: some sphere contains many lattice points of a cube](../../../../../Combinatorics/additive-combinatorics/progressions-dense-sets/roth-numbers-and-three-term-progressions/bounds-for-roth-numbers/behrend-large-sphere.md)

## Sources

- Imre Z. Ruzsa, Endre Szemerédi, "Triple systems with no six points carrying three triangles", Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely 1976), Colloq. Math. Soc. János Bolyai 18 (1978).
- Felix A. Behrend, "On sets of integers which contain no three terms in arithmetical progression", Proc. Nat. Acad. Sci. USA 32 (1946).
- Yufei Zhao, "Graph Theory and Additive Combinatorics", Cambridge University Press (2023), author's homepage copy, Section 2.4 (proof of Theorem 2.4.1: the tripartite graph on $\mathbb{Z}/M\mathbb{Z}$ in which every edge lies in a unique triangle) and Section 2.5 (Theorem 2.5.1, Behrend's construction, and Corollary 2.5.2).
