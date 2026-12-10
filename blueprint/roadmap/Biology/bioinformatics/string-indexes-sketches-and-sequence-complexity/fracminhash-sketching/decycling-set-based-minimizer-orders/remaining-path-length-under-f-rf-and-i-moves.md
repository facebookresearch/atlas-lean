# Remaining path length under F-, RF- and I-moves

This page is about how the remaining path length of a minimum decycling set of the de Bruijn graph changes when the set is modified by one local move: an F-move, an RF-move or an I-move. The remaining path length measures the window guarantee of the sketching method that selects the set's $k$-mers.

**Window guarantees and decycling sets.** Let $D_k$ be the de Bruijn graph of order $k$ over an alphabet $\Sigma$ of size $\sigma$: its nodes are the $\sigma^k$ $k$-mers, with an edge $x \to y$ when the length-$(k-1)$ suffix of $x$ equals the prefix of $y$. A set $M$ of $k$-mers is a **decycling set** (an unavoidable set, or universal hitting set for all lengths) if $D_k \setminus M$ is acyclic; its **remaining path length** is the length of the longest path in the DAG $D_k \setminus M$. A context-free sketching method that selects $k$-mers by membership in a set $M$ has a **window guarantee** (every sufficiently long window of every sequence contributes a $k$-mer to the sketch) if and only if $M$ is a decycling set, and the guaranteed window size is governed by the remaining path length. Conversely, every sketching method with a window guarantee defines a decycling set.

**Minimum decycling sets.** A **minimum decycling set** (MDS) is a decycling set of smallest size. The cycles of $D_k$ obtained by rotating a $k$-mer (pure cycling registers) partition the nodes, so every decycling set meets every rotation class. By the theorems of Mykkeltveit and Champarnaud, an MDS contains exactly one $k$-mer per rotation class, and its size is the number of necklaces of length $k$.

**Companions and F-moves.** For $f \in \Sigma^{k-1}$ the left companions are $\mathrm{lc}(f) = \{af : a \in \Sigma\}$ and the right companions are $\mathrm{rc}(f) = \{fa : a \in \Sigma\}$; every left companion of $f$ has an edge to every right companion of $f$. An **F-move** at $f$ replaces the left companions by the right companions,

$$
fM = \big(M \setminus \mathrm{lc}(f)\big) \cup \mathrm{rc}(f), \qquad \text{valid when } \mathrm{lc}(f) \subseteq M ,
$$

and an RF-move is the reverse replacement, $\big(M\setminus\mathrm{rc}(f)\big)\cup\mathrm{lc}(f)$, valid when $\mathrm{rc}(f)\subseteq M$. The order of the two operations matters only when $f=a^{k-1}$ is a homopolymer: then $af=fa=a^k$ lies in both companion sets and must stay in $fM$. The source writes $fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging the left companions for the right ones; read as $\big(M\cup\mathrm{rc}(f)\big)\setminus\mathrm{lc}(f)$, it would drop $a^k$ and leave the loop $a^k\to a^k$, for example for $\sigma=k=2$, $M=\{00,10,11\}$ and $f=0$.

**I-moves.** An **I-move** at $f$ is valid in $M$ when, for every $a \in \Sigma$, $af$ or $fa$ lies in $M$, and $M$ contains some but not all of $\mathrm{lc}(f)$, so that neither the F-move nor the RF-move at $f$ is valid. The I-move exchanges each left companion $af$ of $f$ in $M$ for the right companion $fa$, and leaves the right companions of $f$ already in $M$ in place.

**Proposition.** A valid F-move or RF-move on an MDS changes its remaining path length by at most $1$ in either direction. A valid I-move, which exchanges a mixed subset of left and right companions, can increase it by at most $1$ or decrease it by up to half.

## Remarks

Marçais, DeBlasio and Kingsford state the effect on the window as their Proposition 7: "An F-move or RF-move can increase or decrease the remaining path length by at most $1$. An I-move can increase the remaining path length by at most $1$ or decrease it by at most half." (Section 5.2). There the remaining path length is that "of an MDS, $M$," (Section 5.2), $fM$ designates "the set obtained by the valid F-move $f$ from $M$", which "is a valid operation only when $M$ contains" $\mathrm{lc}(f)$ (Section 4.1), and the proof argues for a valid F-move and "For a valid I-move"; the source leaves validity and the MDS implicit in Proposition 7.

## Expansion

Local search over the moves finds MDSs with short remaining path length, and computational evidence suggests that the Mykkeltveit set is already close to the minimum.

The following is derived here, not stated in the source. The effect on the window fails for a move that is not valid, on a set that is not an MDS: take the binary alphabet with $k = 4$ and $M$ all $4$-mers but $1101$, $1010$, $0100$, $1001$ and $0011$, whose complement induces only the path $1101 \to 1010 \to 0100 \to 1001 \to 0011$; the F-move at $010$, not valid as $1010 \notin M$, removes $0010$ and adds $0100$, and the complement $\{1101, 1010, 1001, 0011, 0010\}$ then induces only the arcs $1101 \to 1010$, $1001 \to 0010$ and $1001 \to 0011$, so the remaining path length falls by $3$.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 5.2, Proposition 7; open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), <https://doi.org/10.48550/arXiv.2311.03592>.
- J. Mykkeltveit, "A proof of Golomb's conjecture for the de Bruijn graph", Journal of Combinatorial Theory, Series B 13 (1972), 40–45, <https://doi.org/10.1016/0095-8956(72)90006-8>.
