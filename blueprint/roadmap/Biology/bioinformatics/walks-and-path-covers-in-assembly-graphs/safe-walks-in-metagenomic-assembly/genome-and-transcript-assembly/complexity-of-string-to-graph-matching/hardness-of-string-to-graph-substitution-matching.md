# Hardness of string-to-graph substitution matching

**Problems.** A *labeled graph* $G=(V,E,\sigma)$ is a directed graph with a labeling $\sigma:V\to\Sigma^*$ of its vertices by strings over an alphabet $\Sigma$. A *path* $p=v_1v_2\cdots v_z$ follows edges of $G$ and **need not be simple**: it may visit a vertex more than once. It spells $\sigma(p)=\sigma(v_1)\sigma(v_2)\cdots\sigma(v_z)$. An *edit operation* (substitution) on a string replaces the symbol at one position by a different symbol of $\Sigma$; an edit operation of $G$ is an edit operation of a label $\sigma(v)$. Edits of $G$ act on the labels themselves, so every visit of a path to $v$ reads the same edited label $\sigma(v)$. A path $p$ is an *approximate matching* of a query string $s$ if, after $k_1\ge0$ edit operations of labels of $G$, $\sigma(p)=s'$ for a string $s'$ obtained from $s$ by $k_2\ge0$ edit operations; it requires $k=k_1+k_2$ edits. It is a *restricted approximate matching* if, after $k\ge0$ edit operations of labels of $G$ only, $\sigma(p)=s$. Given $G$ and $s$:
- **String to Graph Approximate Matching**: find an approximate matching of $s$ requiring the minimum number of edit operations.
- **String to Graph Restricted Approximate Matching**: find a restricted approximate matching of $s$ requiring the minimum number of edit operations.
- **String to Graph Compatibility Matching** (decision): is there a path *compatible* with $s$, i.e. a restricted approximate matching of $s$ with any number of edit operations of graph labels?

A directed graph has **distance one from a DAG** if removing a single vertex leaves a directed acyclic graph.

**Theorems.**
1. Compatibility Matching is NP-complete, even when all labels have length one, and even over a binary alphabet.
2. Consequently Restricted Approximate Matching admits no polynomial-time approximation within any factor unless P = NP (already deciding feasibility is hard), even with length-one labels or a binary alphabet.
3. Restricted Approximate Matching is W[2]-hard parameterized by the number of substitutions, even when the graph is at distance one from a DAG.
4. Approximate Matching (substitutions on both sides) is W[2]-hard parameterized by the number of substitutions, even at distance one from a DAG, and cannot be approximated within factors $\Omega(\log|V|)$ or $\Omega(\log|s|)$ unless P = NP.
5. With length-one labels, Compatibility Matching parameterized by $|s|$ is fixed-parameter tractable: it can be decided in time $2^{O(|s|)}\,O(|s|^{|s|+1}|V|^2\log|V|)$.

Restricting edits to the graph labels thus makes even feasibility intractable.

## Expansion

Compatibility asks for a path whose spelled length fits $s$ exactly, because substitutions on graph labels cannot change lengths; they can fix any mismatch except that a vertex visited twice must read the same edited label both times. The NP-hardness reduction is from $h$-Path (is there a simple path with $h$ vertices?): with unit labels and a query $s$ of $h$ distinct symbols, a compatible path can never revisit a vertex, so compatible paths are exactly simple paths with $h$ vertices. A separate reduction, whose query also forces distinct vertices, keeps the alphabet binary. The W[2]-hardness reductions are from Minimum Set Cover, with the number of substitutions corresponding to the number of chosen sets. The approximation lower bounds inherit Set Cover's logarithmic inapproximability. The FPT algorithm uses color coding: a compatible path visits a set $V(p)$ of $k\le|s|$ distinct vertices, a perfect hash family colors $V(p)$ with $k$ distinct colors, and a guessed map from colors to symbols forces all visits to a vertex to read the same symbol; dynamic programming over positions of $s$ and end vertices then decides whether such a (not necessarily simple) path exists.

## Sources

- R. Dondi, G. Mauri, I. Zoppis, "Complexity Issues of String to Graph Approximate Matching", arXiv:2001.01961 (2020), Section 2 (paths not necessarily simple, edit operations on the labels $\sigma(v)$, Problems 1–3 and compatibility), Section 3 (NP-completeness and inapproximability of compatibility and restricted matching), Section 4 (distance one from a DAG, Lemma 3; W[2]-hardness and logarithmic inapproximability), Section 5 (color-coding FPT algorithm parameterized by $|s|$), <https://doi.org/10.48550/arXiv.2001.01961>.
