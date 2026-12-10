# Distinct valid F-moves on an MDS commute

This page asks whether two different valid F-moves on a minimum decycling set of the de Bruijn graph interfere: whether applying one keeps the other valid, and whether the order in which they are applied changes the resulting set.

**De Bruijn graph and decycling sets.** Let $D_k$ be the de Bruijn graph of order $k$ over an alphabet $\Sigma$ of size $\sigma$: its nodes are the $\sigma^k$ $k$-mers, with an edge $x \to y$ when the length-$(k-1)$ suffix of $x$ equals the prefix of $y$. A set $M$ of $k$-mers is a **decycling set** (an unavoidable set, or universal hitting set for all lengths) if $D_k \setminus M$ is acyclic.

**Minimum decycling sets.** A **minimum decycling set** (MDS) is a decycling set of smallest size. The cycles of $D_k$ obtained by rotating a $k$-mer (pure cycling registers) partition the nodes, so every decycling set meets every rotation class. By the theorems of Mykkeltveit and Champarnaud, an MDS contains exactly one $k$-mer per rotation class, and its size is the number of necklaces of length $k$.

**Companions and F-moves.** For $f \in \Sigma^{k-1}$ the left companions are $\mathrm{lc}(f) = \{af : a \in \Sigma\}$ and the right companions are $\mathrm{rc}(f) = \{fa : a \in \Sigma\}$; every left companion of $f$ has an edge to every right companion of $f$. An **F-move** at $f$ replaces the left companions by the right companions,

$$
fM = \big(M \setminus \mathrm{lc}(f)\big) \cup \mathrm{rc}(f), \qquad \text{valid when } \mathrm{lc}(f) \subseteq M ,
$$

and $f$ is then called a valid F-move in $M$. For two F-moves, $f_1 f_2 M$ denotes $f_1(f_2 M)$. The order of the two operations matters only when $f=a^{k-1}$ is a homopolymer: then $af=fa=a^k$ lies in both companion sets and must stay in $fM$. The source writes $fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging the left companions for the right ones; read as $\big(M\cup\mathrm{rc}(f)\big)\setminus\mathrm{lc}(f)$, it would drop $a^k$ and leave the loop $a^k\to a^k$, for example for $\sigma=k=2$, $M=\{00,10,11\}$ and $f=0$.

**Lemma.** If $f_1 \ne f_2$ are both valid F-moves in an MDS $M$, then $f_1$ is valid in $f_2 M$, $f_2$ is valid in $f_1 M$, and $f_1 f_2 M = f_2 f_1 M$.

## Remarks

Marçais, DeBlasio and Kingsford state the lemma as their Lemma 1 (Commutative property): "Let $M$ be an MDS and $f_{1},f_{2}\in\Sigma^{k-1}$ be two valid F-moves in $M$, then $f_{1}$ is a valid F-move in $f_{2}M$, $f_{2}$ is valid in $f_{1}M$, and $f_{1}f_{2}M=f_{2}f_{1}M$." Its proof opens "The left companions of $f_{1}$ and $f_{2}$ are all in different PCRs" (Section 8.1); the source leaves $f_1 \ne f_2$ implicit in its "two valid F-moves" and in this sentence.

## Expansion

The following is derived here, not stated in the source. The lemma needs $f_1 \ne f_2$: over the binary alphabet with $k = 2$, $M = \{00, 10, 11\}$ is an MDS, one $2$-mer for each of the rotation classes $\{00\}$, $\{11\}$, $\{01, 10\}$, with complement $\{01\}$ acyclic, and the F-move at $f = 0$ is valid, as $\mathrm{lc}(0) = \{00, 10\} \subseteq M$; but $fM = \{00, 01, 11\}$ does not contain $10$, so $f$ is not valid in $fM$.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 8.1, Lemma 1 (Commutative property); open copy: <https://par.nsf.gov/servlets/purl/10572285>. Preprint version: arXiv:2311.03592v1 (2023), with Lemma 1 in its Supplementary Material, Section 2, <https://doi.org/10.48550/arXiv.2311.03592>.
- J. Mykkeltveit, "A proof of Golomb's conjecture for the de Bruijn graph", Journal of Combinatorial Theory, Series B 13 (1972), 40–45, <https://doi.org/10.1016/0095-8956(72)90006-8>.
