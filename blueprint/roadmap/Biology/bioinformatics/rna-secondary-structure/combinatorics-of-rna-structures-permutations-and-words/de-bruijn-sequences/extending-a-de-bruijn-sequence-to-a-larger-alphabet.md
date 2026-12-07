# Extending a de Bruijn sequence to a larger alphabet with evenly spread new symbols

**Setting.** A de Bruijn sequence of order $n$ over a $k$-symbol alphabet is a circular word of length $k^n$ in which every length-$n$ word occurs exactly once; equivalently, an Eulerian cycle in the de Bruijn graph $G(k,n-1)$, or a Hamiltonian cycle in $G(k,n)$, where $G(k,n)$ has the $k^n$ words of length $n$ as vertices and $k^{n+1}$ edges. A *subsequence* of a circular word is obtained by deleting symbols (not necessarily contiguous ones).

**Theorem.** Let $n \ge 1$ and $k \ge 1$. For every de Bruijn sequence $v$ of order $n$ over a $k$-symbol alphabet there is a de Bruijn sequence $w$ of the same order $n$ over the alphabet enlarged by one new symbol such that $v$ is a subsequence of $w$ and every $n+2k-1$ consecutive symbols of $w$ contain at least one occurrence of the new symbol. Equivalently, between two successive occurrences of the new symbol there are at most $n+2k-2$ other symbols.

**Complexity.** One construction of such a $w$ chooses, for each of the $k^{n-1}$ blocks of $k$ consecutive edges of the Eulerian cycle of $v$ in $G(k,n-1)$, a word of length $n-1$ that is the head of an edge of the block, different words for different blocks. Made as a maximum flow in the network with a source, a sink, a node for each word of length $n-1$ and a node for each block, and edges of capacity $1$ from the source to each word, from each word to a block once for each edge of the block it is the head of, and from each block to the sink ($2k^{n-1}+2$ nodes and $(k+2)k^{n-1}$ edges), this choice takes $O(k^{3n-2})$ mathematical operations with the Edmonds–Karp algorithm.

**Example.** For the binary order-3 sequence $v=[11000101]$, the ternary order-3 sequence

$$w = [122212111002202000120102101]$$

contains $v$ as a subsequence, and every 6 consecutive symbols of $w$ contain a $2$.

## Remarks

The source states its Theorem 1 with no condition on $n$ or $k$; its proof takes "the Eulerian cycle determined by $v$ in $G(k,n-1)$" and divides its head vertices "in $k^{n-1}$ consecutive sections, each has $k$ vertices" (Section 2.4), so it presupposes $n \ge 1$ and $k \ge 1$.

Its Proposition 1 bounds "a construction that proves Theorem 1" by $O(k^{3n-2})$ operations "for order $n$ and every $k$-symbol alphabet" (Section 1), and its proof bounds the maximum-flow step, "The search of the maximum flow is the most expensive part of the construction", by "Edmonds-Karp algorithm has running time $O(|V|^{2}|E|)$" applied to its network (Section 2.5); the proposition fails for $k = 1$, see the Expansion.

Its proof of Theorem 1 says "Inside the petal, for any $n-1$ consecutive edges there is one edge labelled with $s$" (Section 2.4); this fails, see the Expansion.

## Expansion

The edge set of a de Bruijn graph partitions into disjoint cycles indexed by the circular words one symbol longer. Words over the enlarged alphabet that contain the new symbol $s$ form, in the *augmenting graph* (word graph restricted to arcs with an endpoint containing $s$), closed cycles called *petals*; a petal for an old vertex $u$ passes through exactly one old vertex, namely $u$, so it can be spliced into an old Eulerian cycle at $u$ without changing the order of the old symbols. A *petals tree*, rooted at the old cycle and ordered by the number of occurrences of $s$, organises all circular words containing $s$ so that every new word is inserted exactly once.

The given $v$ is an Eulerian cycle with $k^n$ edges in the order-$(n-1)$ de Bruijn graph; its head vertices are cut into $k^{n-1}$ consecutive *sections* of $k$ vertices. The *distribution graph* is bipartite between old vertices and sections, with an edge for each occurrence of a vertex in a section; counted so, as the source's proof of its Lemma 1 counts, it is $k$-regular, so it has a perfect matching, computed as a maximum flow with the Edmonds-Karp algorithm. Placing one petal per section at the matched vertex puts consecutive petals at most $2k-1$ edges apart. Inside a petal every $n$ consecutive edges include one labelled $s$, and the last arc of a petal for $a_1\cdots a_{n-1}$ is $sa_1\cdots a_{n-2}\to a_1\cdots a_{n-1}$. Together these give an occurrence of $s$ in every $n+2k-1$ consecutive symbols.

Derived here, not stated in the source: inside a petal, $n-1$ consecutive edges need not include one labelled $s$. At order $3$ the source's petal $[012]$ for the vertex $01$ (Figure 5) has the edges $01\to12$, $12\to20$ and $20\to01$, labelled $2$, $0$ and $1$, and the last two carry no $2$. Every $n$ consecutive edges of a petal do include one: a run of $n-1$ edges not labelled $s$ ends at a vertex without $s$, an old vertex, and a petal meets an old vertex only at its base, where it ends. So after the last edge labelled $s$ of a petal come at most $n-1$ other edges of the petal, then at most $2k-1$ old edges before the next petal, whose first edge is labelled $s$: at most $n+2k-2$ consecutive symbols of $w$ without $s$, as the theorem states.

Derived here, not stated in the source: the theorem needs $n \ge 1$ and $k \ge 1$. For $n = 0$ and $k \ge 1$, a de Bruijn sequence of order $0$ is a single symbol $[a]$, the only one of order $0$ over the enlarged alphabet that contains it is $[a]$, and its $2k-1 \ge 1$ consecutive symbols contain no new symbol. For $k = 0$ and $n = 1$, the empty sequence is de Bruijn of order $1$ over the empty alphabet, its only extension is $[s]$, and $n+2k-1 = 0$ consecutive symbols contain no symbol at all.

Derived here, not stated in the source: Proposition 1 fails for $k = 1$, as $O(1^{3n-2}) = O(1)$ while a construction writes the $2^n$ symbols of $w$. The maximum-flow step is within the bound for every $k \ge 1$: its capacities are $1$ and its maximum flow is $k^{n-1}$, so the Edmonds–Karp algorithm finds it with at most $k^{n-1}$ augmenting paths, each found in $O(|V|+|E|)$ operations, which is $O(k^{2n-1})$ operations in all, within $O(k^{3n-2})$ as $n \ge 1$; this count of augmenting paths, which the unit capacities bound, gives the Complexity clause, rather than the running time the source applies. As a simple graph, with one edge for each vertex in a section, the distribution graph need not be regular: in the source's example in Section 2.3 the section $(00, 00)$ has the vertex $00$ twice.

Statement prerequisites:

- [Edmonds–Karp maximum flow](../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp.md)

## Sources

- Verónica Becher, Lucas Cortés, "Extending de Bruijn sequences to larger alphabets", Information Processing Letters 168 (2021), 106085, <https://doi.org/10.1016/j.ipl.2020.106085>. Published version of arXiv:1907.00056v2, cited next; the locators refer to that arXiv version.
- Verónica Becher and Lucas Cortés, "Extending de Bruijn sequences to larger alphabets", arXiv:1907.00056v2 (2020), Section 1 (Theorem 1, Proposition 1), Section 2 (Proposition 2, Definitions 1-6, Lemma 1 and the proofs of Theorem 1 and Proposition 1), <https://arxiv.org/abs/1907.00056v2>.
