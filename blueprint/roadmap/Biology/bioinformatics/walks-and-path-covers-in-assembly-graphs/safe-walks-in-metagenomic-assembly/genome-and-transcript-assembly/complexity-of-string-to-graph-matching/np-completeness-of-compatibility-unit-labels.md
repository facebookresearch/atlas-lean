# NP-completeness of compatibility, unit labels

This page is about the String to Graph Compatibility Matching problem when every vertex label is a single symbol. Can some path of a vertex-labeled directed graph spell a query string after any number of symbol substitutions in the graph labels? The page asks how hard this decision is.

**Problem.** A *labeled graph* $G=(V,E,\sigma)$ is a directed graph with a labeling $\sigma:V\to\Sigma^*$ of its vertices by strings over an alphabet $\Sigma$. The length $|\sigma(v)|$ of a label is its number of symbols. A *path* $p=v_1v_2\cdots v_z$ follows edges of $G$ and **need not be simple**: it may visit a vertex more than once. It spells $\sigma(p)=\sigma(v_1)\sigma(v_2)\cdots\sigma(v_z)$. An *edit operation* (substitution) on a string replaces the symbol at one position by a different symbol of $\Sigma$. An edit operation of $G$ is an edit operation of a label $\sigma(v)$. Edits of $G$ act on the labels themselves, so every visit of a path to $v$ reads the same edited label $\sigma(v)$. A path $p$ is a *restricted approximate matching* of a query string $s$ if, after $k\ge0$ edit operations of labels of $G$ only, $\sigma(p)=s$. Given $G$ and $s$, **String to Graph Compatibility Matching** (decision) asks: is there a path *compatible* with $s$, i.e. a restricted approximate matching of $s$ with any number of edit operations of graph labels? *All labels have length one* means $|\sigma(v)|=1$ for every vertex $v$. A decision problem is *NP-complete* if it is in NP (a proposed solution can be checked in polynomial time) and every problem in NP reduces to it in polynomial time.

**Theorem.** Compatibility Matching is NP-complete, even when all labels have length one.

## Expansion

Compatibility asks for a path whose spelled length fits $s$ exactly, because substitutions on graph labels cannot change lengths. They can fix any mismatch, except that a vertex visited twice must read the same edited label both times. The NP-hardness reduction is from $h$-Path (is there a simple path with $h$ vertices?). With unit labels and a query $s$ of $h$ distinct symbols, a compatible path can never revisit a vertex, so compatible paths are exactly simple paths with $h$ vertices.

## Sources

- R. Dondi, G. Mauri, I. Zoppis, "Complexity Issues of String to Graph Approximate Matching", arXiv:2001.01961 (2020), Section 3.1 (Graph Labels of Length One), Theorem 1, <https://doi.org/10.48550/arXiv.2001.01961>.
