# Non-key k-mers share their successor's color set

This page concerns which nodes of a node-centric colored de Bruijn graph need an explicitly stored color set. It defines key $k$-mers and asks how the color set of a node that is not a key $k$-mer relates to the color sets of the nodes after it in the graph.

Let $D = (R_1, \dots, R_n)$ be reference sequences (with their reverse complements; a reference made of several disjoint sequences counts as that many separate references). For a string $x$, $x[a..b]$ is its substring from position $a$ to position $b$, and a $k$-mer is a string of length $k$. Let the node-centric de Bruijn graph of order $k$ have the distinct $k$-mers of $D$ as nodes and an edge $u \to v$ when $u[2..k] = v[1..k-1]$. An *out-neighbour* of $v$ is a node $u$ with an edge $v \to u$, and the *outdegree* and *indegree* of a node are the numbers of its outgoing and incoming edges. The first and last $k$-mers of a reference $R_i$ are $R_i[1..k]$ and $R_i[|R_i|-k+1..|R_i|]$. The *color set* $S(x) \subseteq \{1, \dots, n\}$ of a $k$-mer $x$ is the set of indices $i$ with $x$ (or its reverse complement) in $R_i$. The *forward walk* from a node repeatedly steps from the current node to its unique out-neighbour.

**Key $k$-mers.** Call a node $v$ a *key $k$-mer* if (1) some out-neighbour of $v$ is the first $k$-mer of a reference sequence, (2) $v$ is the last $k$-mer of a reference sequence, (3) some out-neighbour of $v$ has indegree at least $2$, or (4) $v$ has outdegree at least $2$.

**Lemma.** If $v$ is not a key $k$-mer, then $v$ has exactly one out-neighbour $u$ and $S(v) = S(u)$. Consequently the color set of every node equals that of the first key $k$-mer reached by the unique forward walk from it, and only key $k$-mers need explicit color sets.

## Expansion

For the lemma: not (2) means $v$ ends no reference, so its outdegree is at least $1$, and not (4) caps it at $1$; let $u$ be the unique out-neighbour. Every reference through $v$ continues to $u$, since none ends at $v$, so $S(v) \subseteq S(u)$. Conversely $u$ has indegree $1$ by not (3), and no reference starts at $u$ by not (1), so every reference through $u$ arrives from $v$ and $S(u) \subseteq S(v)$. The forward walk from a non-key node passes only through outdegree-one nodes and must stop at a key node, because reference ends are key. So the key $k$-mers, essentially the ends of colored unitigs, suffice. Storing additional color-set pointers on every $d$-th node of these walks bounds lookups by $d$ steps.

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin, S. J. Puglisi, "Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes", *Bioinformatics* (2023), Section 3.3 (definition of key $k$-mers and Lemma 1), <https://doi.org/10.1093/bioinformatics/btad233> (PMC10311346).
