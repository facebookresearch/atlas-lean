# F-moves between minimum decycling sets of the de Bruijn graph

**Window guarantees and decycling sets.** Let $D_k$ be the de Bruijn graph of order $k$ over an alphabet $\Sigma$ of size $\sigma$: its nodes are the $\sigma^k$ $k$-mers, with an edge $x \to y$ when the length-$(k-1)$ suffix of $x$ equals the prefix of $y$. A set $M$ of $k$-mers is a **decycling set** (an unavoidable set, or universal hitting set for all lengths) if $D_k \setminus M$ is acyclic; its **remaining path length** is the length of the longest path in the DAG $D_k \setminus M$. A context-free sketching method that selects $k$-mers by membership in a set $M$ has a **window guarantee** (every sufficiently long window of every sequence contributes a $k$-mer to the sketch) if and only if $M$ is a decycling set, and the guaranteed window size is governed by the remaining path length. Conversely, every sketching method with a window guarantee defines a decycling set.

**Minimum decycling sets.** The cycles of $D_k$ obtained by rotating a $k$-mer (pure cycling registers) partition the nodes, so every decycling set meets every rotation class. By the theorems of Mykkeltveit and Champarnaud, a **minimum decycling set** (MDS) contains exactly one $k$-mer per rotation class, and its size is the number of necklaces of length $k$.

**Companions and F-moves.** For $f \in \Sigma^{k-1}$ the left companions are $\mathrm{lc}(f) = \{af : a \in \Sigma\}$ and the right companions are $\mathrm{rc}(f) = \{fa : a \in \Sigma\}$; every left companion of $f$ has an edge to every right companion of $f$. An **F-move** at $f$ replaces the left companions by the right companions,

$$
fM = \big(M \setminus \mathrm{lc}(f)\big) \cup \mathrm{rc}(f), \qquad \text{valid when } \mathrm{lc}(f) \subseteq M ,
$$

and an RF-move is the reverse replacement, $\big(M\setminus\mathrm{rc}(f)\big)\cup\mathrm{lc}(f)$, valid when $\mathrm{rc}(f)\subseteq M$. The order of the two operations matters only when $f=a^{k-1}$ is a homopolymer: then $af=fa=a^k$ lies in both companion sets and must stay in $fM$. The source writes $fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging the left companions for the right ones; read as $\big(M\cup\mathrm{rc}(f)\big)\setminus\mathrm{lc}(f)$, it would drop $a^k$ and leave the loop $a^k\to a^k$, for example for $\sigma=k=2$, $M=\{00,10,11\}$ and $f=0$.

**Proposition (existence).** Every MDS $M$ contains $\mathrm{lc}(f)$ for some $f \in \Sigma^{k-1}$ and $\mathrm{rc}(f')$ for some $f' \in \Sigma^{k-1}$.

**Proposition (F-moves preserve minimum decycling sets).** If $M$ is an MDS and $\mathrm{lc}(f) \subseteq M$, then $fM$ is an MDS.

**Lemma (commutativity).** If $f_1 \ne f_2$ are both valid F-moves in an MDS $M$, then $f_1$ is valid in $f_2 M$, $f_2$ is valid in $f_1 M$, and $f_1 f_2 M = f_2 f_1 M$.

**Proposition (effect on the window).** A valid F-move or RF-move on an MDS changes its remaining path length by at most $1$ in either direction. A valid I-move, which exchanges a mixed subset of left and right companions, can increase it by at most $1$ or decrease it by up to half.

## Remarks

Marçais, DeBlasio and Kingsford state the lemma as their Lemma 1 (Commutative property): "Let $M$ be an MDS and $f_{1},f_{2}\in\Sigma^{k-1}$ be two valid F-moves in $M$, then $f_{1}$ is a valid F-move in $f_{2}M$, $f_{2}$ is valid in $f_{1}M$, and $f_{1}f_{2}M=f_{2}f_{1}M$." Its proof opens "The left companions of $f_{1}$ and $f_{2}$ are all in different PCRs" (Section 8.1); the source leaves $f_1 \ne f_2$ implicit in its "two valid F-moves" and in this sentence.

They state the effect on the window as their Proposition 7: "An F-move or RF-move can increase or decrease the remaining path length by at most $1$. An I-move can increase the remaining path length by at most $1$ or decrease it by at most half." (Section 5.2). There the remaining path length is that "of an MDS, $M$," (Section 5.2), $fM$ designates "the set obtained by the valid F-move $f$ from $M$", which "is a valid operation only when $M$ contains" $\mathrm{lc}(f)$ (Section 4.1), and the proof argues for a valid F-move and "For a valid I-move"; the source leaves validity and the MDS implicit in Proposition 7.

## Expansion

For existence, suppose no right-companion set lies in $M$. Every $k$-mer $m$ is a left companion of its suffix $f_m$, and its out-neighbours are exactly $\mathrm{rc}(f_m)$, so some out-neighbour lies outside $M$. A walk avoiding $M$ can therefore be continued forever, and by finiteness it closes a cycle, contradicting decycling; the same argument on reversed edges gives a left-companion set. For preservation, the companions of $f$ form a complete bipartite block $K_{\sigma,\sigma}$. Any cycle through a right companion $fa$ enters it from some left companion, so with all of $\mathrm{lc}(f)$ removed no cycle passes through the block. Swapping in $\mathrm{rc}(f)$ blocks exactly the same cycles, and the swap keeps one $k$-mer per rotation class, because $af$ and $fa$ are rotations of each other. Sets reachable from the Mykkeltveit MDS by F-moves and I-moves form a graph on MDSs, and the paper conjectures that this graph is connected, so all MDSs can be enumerated by these local moves. Local search over the moves finds MDSs with short remaining path length, and computational evidence suggests that the Mykkeltveit set is already close to the minimum.

The following is derived here, not stated in the source. The lemma needs $f_1 \ne f_2$: over the binary alphabet with $k = 2$, $M = \{00, 10, 11\}$ is an MDS, one $2$-mer for each of the rotation classes $\{00\}$, $\{11\}$, $\{01, 10\}$, with complement $\{01\}$ acyclic, and the F-move at $f = 0$ is valid, as $\mathrm{lc}(0) = \{00, 10\} \subseteq M$; but $fM = \{00, 01, 11\}$ does not contain $10$, so $f$ is not valid in $fM$. The effect on the window fails for a move that is not valid, on a set that is not an MDS: take the binary alphabet with $k = 4$ and $M$ all $4$-mers but $1101$, $1010$, $0100$, $1001$ and $0011$, whose complement induces only the path $1101 \to 1010 \to 0100 \to 1001 \to 0011$; the F-move at $010$, not valid as $1010 \notin M$, removes $0010$ and adds $0100$, and the complement $\{1101, 1010, 1001, 0011, 0010\}$ then induces only the arcs $1101 \to 1010$, $1001 \to 0010$ and $1001 \to 0011$, so the remaining path length falls by $3$.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 1 (window guarantee and decycling sets), Section 4 (pure cycling registers and minimum decycling sets; Section 4.1, F-moves and Propositions 1 and 2; Section 4.2, I-moves; Section 4.3, Conjectures 1 and 2), Section 5.2 (remaining path length, Proposition 7), Section 8.1 (Lemma 1 and its proof); open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), with Lemma 1 in its Supplementary Material, Section 2, <https://doi.org/10.48550/arXiv.2311.03592>.
- J. Mykkeltveit, "A proof of Golomb's conjecture for the de Bruijn graph", Journal of Combinatorial Theory, Series B 13 (1972), 40–45, <https://doi.org/10.1016/0095-8956(72)90006-8>.
