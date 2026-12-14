# The complement of a simple polygon has at most two components

Let $n \ge 3$ and let $v_0, \dots, v_{n-1}$ be points of $\mathbb{R}^2$, indexed modulo $n$, with $v_i \ne v_{i+1}$ for every $i$. Write $E_i = [v_i, v_{i+1}]$ for the closed edge from $v_i$ to the next vertex, and suppose that for distinct $i$ and $j$, $E_i \cap E_j = \{v_j\}$ if $j = i + 1$, $E_i \cap E_j = \{v_i\}$ if $i = j + 1$, and $E_i \cap E_j = \varnothing$ otherwise, so that the vertices form a [simple polygon](simple-polygons.md) with boundary $P = \bigcup_{i=0}^{n-1} E_i$. Then the subspace $\mathbb{R}^2 \setminus P$ has at most two connected components.

## Sources

- J. Erickson, *Computational Topology*, lecture notes, University of Illinois, 2023, Chapter 1 (Simple polygons), <https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/01-simple-polygons.pdf>: Section 1.2, Lemma $\le 2$, p. 3.
