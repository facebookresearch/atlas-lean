# Extending a de Bruijn sequence to a larger alphabet with evenly spread new symbols

**Setting.** A de Bruijn sequence of order $n$ over a $k$-symbol alphabet is a circular word of length $k^n$ in which every length-$n$ word occurs exactly once. A *subsequence* of a circular word is obtained by deleting symbols (not necessarily contiguous ones).

**Theorem.** Let $n \ge 1$ and $k \ge 1$, and let $v = v_0 \cdots v_{k^n-1}$ be a de Bruijn sequence of order $n$ over a $k$-symbol alphabet, with positions read modulo $k^n$. The edge at position $i$ is $v_i \cdots v_{i+n-1}$, and its head is $v_{i+1} \cdots v_{i+n-1}$. For $0 \le b < k^{n-1}$, block $b$ holds the $k$ edges at positions $bk, \dots, bk+k-1$. Let $N$ be the network with a source, a sink, a node for each word of length $n-1$ and a node for each block. It has an arc of capacity $1$ from the source to each word, from the head of each edge of a block to that block (one arc per edge; parallel arcs add up) and from each block to the sink: $2k^{n-1}+2$ nodes and $(k+2)k^{n-1}$ arcs. Let $f$ be the flow that the Edmonds–Karp algorithm returns on $N$. Then $f$ is a feasible flow of value $k^{n-1}$. For each block $b$ there are an edge of $b$, at position $p(b)$, and its head $c(b)$, with $f = 1$ on the arc from $c(b)$ to $b$ and $c(b) \ne c(b')$ for $b \ne b'$. There is also a de Bruijn sequence $w$ of order $n$ over the alphabet enlarged by one new symbol such that:

- $v$ is a subsequence of $w$;
- every $n+2k-1$ consecutive symbols of $w$ contain the new symbol; equivalently, between two successive occurrences of the new symbol there are at most $n+2k-2$ other symbols;
- the circular sequence of edges of $w$ is the sequence of edges of $v$ with, for each block $b$, a nonempty closed walk from $c(b)$ to $c(b)$ inserted right after the edge at position $p(b)$, each edge of the walk containing the new symbol.

**Complexity.** There is a constant $C$ such that, for all $n \ge 1$, $k \ge 1$ and $v$ as above, computing $f$ and reading off the choice takes at most $C k^{3n-2}$ operations, counted as follows, with $M = 2k^{n-1}+2$ the number of nodes:

- $M^2$ to initialize the capacity matrix, and two per arc, to accumulate the arcs and to scan them for the assignment;
- in each round of the Edmonds–Karp algorithm, $2M^2$ for the residual matrix and its transpose, plus one for each vertex the breadth-first search from the sink in the transposed residual graph processes and one for each adjacency entry it inspects;
- when the round finds an augmenting path, $M$ for each vertex of the path except the last, and $3$ for each of its edges.

## Remarks

**The source's claims beyond the statement above.** Its proof of Theorem 1 takes "the Eulerian cycle determined by $v$ in $G(k,n-1)$" and divides its head vertices "in $k^{n-1}$ consecutive sections, each has $k$ vertices" (Section 2.4). Its Proposition 1 reads "For order $n$ and every $k$-symbol alphabet there is a construction that proves Theorem 1 in $O(k^{3n-2})$ mathematical operations" (Section 1); its proof says "The search of the maximum flow is the most expensive part of the construction" and "Edmonds-Karp algorithm has running time $O(|V|^{2}|E|)$" (Section 2.5). Its Section 1 says: "For example, for this de Bruijn sequence of order 3 over the alphabet $\{0, 1\}$, $v = [11000101]$ the following de Bruijn sequence of order 3 over the alphabet $\{0, 1, 2\}$ satisfies the conditions of the theorem: $w = [122212111002202000120102101]$ because $v$ is a subsequence of $w$ and given any $n+2k-1=6$ consecutive symbols in $w$ there is at least one occurrence of the symbol 2" (displays set inline).

## Related topics

- [Becher–Cortés extension of a de Bruijn sequence by one new symbol](../../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/exists-option-extension.md) states the existence part of the same theorem: a de Bruijn sequence $w$ of order $n$ over the alphabet enlarged by one new symbol in which $v$, read as a linear word, is a subsequence and every $n+2k-1$ cyclically consecutive symbols contain the new symbol, with no flow network, choice of heads or operation count.

## Sources

- Verónica Becher, Lucas Cortés, "Extending de Bruijn sequences to larger alphabets", Information Processing Letters 168 (2021), 106085, <https://doi.org/10.1016/j.ipl.2020.106085>. Published version of arXiv:1907.00056v2, cited next; the locators refer to that arXiv version.
- Verónica Becher and Lucas Cortés, "Extending de Bruijn sequences to larger alphabets", arXiv:1907.00056v2 (2020), Section 1 (Theorem 1, Proposition 1), Section 2 (Proposition 2, Definitions 1-6, Lemma 1 and the proofs of Theorem 1 and Proposition 1), <https://arxiv.org/abs/1907.00056v2>.
